"""Per-prefix energy, validation controls and a test spectral direction.

This is an optional analysis of a fixed panel. No test direction enters the
validation fit. Store integer within-split article indices, never text.
"""
import argparse
import numpy as np
import torch
from directions import directions, validation_controls, unpack
from response import Decoder, contexts


def panel_keys(split):
    sample, keys = contexts(split)
    slots = np.arange(len(sample)).reshape(-1, 8).T.ravel()[:64]
    return sample[slots, -129:-1], np.asarray(keys)[slots]


def panel(split):
    tokens, keys = panel_keys(split)
    ids = keys[:, 0]
    _, groups = np.unique(ids, return_inverse=True)
    return tokens, groups


def call_blocks(model, device, tokens, batch_size=2):
    """Return the fitted decoder and the ordered, unweighted Jacobian blocks."""
    if tuple(tokens.shape) != (64, 128) or batch_size not in (1, 2):
        raise ValueError("Expected 64 length-128 prefixes and a batch size of one or two")
    net = Decoder(model, device)
    net.basis()
    blocks = []
    for i in range(0, 64, batch_size):
        with torch.no_grad():
            state = net.last_inputs(torch.as_tensor(tokens[i:i+batch_size], device=device))
        blocks.append(net.differential(state, False)[0].detach())
    J = torch.cat(blocks).transpose(0, 1)  # head, call, output coordinate, Gram coordinate
    if tuple(J.shape) != (14, 64, 64, 2079) or J.dtype != torch.float64:
        raise ValueError("Invalid binary64 panel")
    return net, J


def run(model, device, tokens, groups):
    net, J = call_blocks(model, device, tokens)
    M = J.reshape(14, -1, 2079)
    energy = J.square().sum((-1, -2))
    V, W = directions(model)[0][:2]
    one, shared = validation_controls(V)
    def per_call(axis):
        q = net.compress(torch.as_tensor(axis.copy(), device=device))[:, 1:, None]
        return (M @ q).reshape(14, 64, -1).square().sum(-1).cpu().numpy()

    # A test direction is used only to bound competitors. Keep the residual
    # relative to the trace of the Gram as well as the Rayleigh fraction.
    gram = M.transpose(-1, -2) @ M
    r = torch.as_tensor(np.load(f'transfer{model}.npz')['r'], device=device)[:, :, None]
    np.testing.assert_allclose(unpack(r.cpu().numpy()[:, :, 0]), V, atol=2e-14)
    for _ in range(150):
        y = gram @ r
        r = y / torch.linalg.vector_norm(y, dim=1, keepdim=True)
    y = gram @ r
    lam = (y*r).sum((1, 2))
    scale = energy.sum(1)
    residual = torch.linalg.vector_norm(y-r*lam[:, None, None], dim=(1, 2))/scale
    np.savez_compressed(f'calls{model}.npz', article=groups, energy=energy.cpu().numpy(),
                        projected=per_call(W), rank_one=per_call(one), shared=per_call(shared),
                        axis=r[:, :, 0].cpu().numpy(), rayleigh=(lam/scale).cpu().numpy(),
                        residual=residual.cpu().numpy())
    print(model, 'max normalized residual', residual.max().item(), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--models', nargs='+', type=int, default=list(range(1, 6)))
    parser.add_argument('--device', default='cuda:0')
    opts = parser.parse_args()
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    val, ids = panel('validation')
    test, groups = panel('test')
    assert len(set(groups)) == 58 and len(set(ids)) == 59
    assert len(set(map(tuple, np.vstack((val, test))))) == 128
    for m in opts.models:
        run(m, opts.device, test, groups)
