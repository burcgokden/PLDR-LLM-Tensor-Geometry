"""Independent last-position log probability readout on the first validation call.

Share the frozen prefix and checkpoint loader. Re-evaluate the active head and
the decoder suffix directly. Compare the four signed calls to the derivative
in the Gram direction, without constructing the compressed Jacobian.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

import argparse
import torch
import torch.nn.functional as F
from response import Decoder, contexts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--device', default='cuda:0')
    args = parser.parse_args()
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    net = Decoder(1, args.device)
    tokens = contexts("validation")[0][0:1, -129:-1]
    x, q, k, v, _, h = net.last_inputs(torch.tensor(tokens, device=args.device))
    q = q[0, 0]
    p = 'decoder.dec_layers.4.'
    a = p + 'mha1.'
    w = net.w
    def affine(z, path):
        return F.linear(z, w[path+'.weight'], w[path+'.bias'])
    def norm(z, path):
        return F.layer_norm(z, (z.shape[-1],), w[path+'.weight'], w[path+'.bias'], 1e-6)
    def operator(D):
        # All metric operations below concern a single head.
        A = norm(D, a+'layernorm1')
        for j in range(8):
            t = a + f'reslayerAs.{j}.'
            f = net.gate(A, t+'denseAs.0')
            A = norm(A + net.gate(f, t+'denseAs.1'), t+'layernormA')
        def par(name):
            return w[a+'plgatt_layer.'+name+'lst'][0]
        y = par('W')@A + par('b')
        return par('a') @ (y.square()*y.sigmoid()+1e-9).pow(par('pw')) + par('ba')
    def logits(G):
        scores = k[0, 0] @ (q[-1]@G) / 8
        head = scores.softmax(0)@v[0, 0]
        hidden = torch.cat((head, h[0, 64:]))
        z = norm(x[0]+affine(hidden, a+'dense'), p+'layernorm1')
        z = norm(z+net.gate(z, p+'ffn'), p+'layernorm2')
        z = F.linear(z, w['final_layer.weight'], w.get('final_layer.bias')).log_softmax(0)
        return z-z.mean()
    U = torch.linalg.qr(q[:-1], mode="complete").Q[:, -2:]
    assert torch.linalg.norm(q[:-1].T@U) < 1e-9
    t = torch.arange(128, device=args.device, dtype=q.dtype).reshape(2, 64)
    X, Y = (t+.15).sin(), (1.73*t).cos()
    D = q.T@q
    G = operator(D)
    assert torch.allclose(G, net.metric(net.last_inputs(torch.tensor(tokens, device=args.device))[1], a)[0, 0], rtol=1e-10, atol=1e-10)
    truth = torch.func.jvp(lambda M: logits(operator(M)), (D,), ((X.T@Y+Y.T@X)/2,))[1]
    size = torch.linalg.norm(truth)
    print('target RMS', (size/len(truth)**.5).item())
    def read(Z, fixed=False):
        rows = torch.cat((q[:-1]+U@Z, q[-1:]))
        return logits(G if fixed else operator(rows.T@rows))
    errors = []
    for j in range(2, 11):
        step = 2.**-j
        def mixed(fixed):
            return ((read(step*(X+Y),fixed)-read(step*(X-Y),fixed)) -
                    (read(step*(-X+Y),fixed)-read(-step*(X+Y),fixed)))/(8*step**2)
        first = (read(step*X)-read(-step*X))/(2*step)
        err = float(torch.linalg.norm(mixed(False)-truth)/size)
        errors.append(err)
        print(j, 'first RMS', float(first.square().mean().sqrt()), 'relative mixed error', err)
        assert not torch.count_nonzero(mixed(True))
        assert first.square().mean().sqrt() < 1.e-9
    assert min(errors) < .005


if __name__ == '__main__':
    main()
