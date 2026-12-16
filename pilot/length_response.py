"""Paired prefix lengths at the original validation directions (Appendix D.5).

Run in a copy of pilot/ with the pinned inputs and transfer, prefix and readout
archives. No token IDs or logits are written. The common output basis is the
centered vocabulary, with root-mean-square scaling.
"""
import argparse
import numpy as np
import torch

from directions import directions
from response import Decoder, contexts
from prefix_response import LAYER, predict, explicit

LENGTHS = (67, 128, 256, 512, 1024)
PRIMARY = LENGTHS.index(128)


def panel(split, device):
    data, pos = contexts(split)
    take = np.arange(len(pos)).reshape(-1, 8).T.ravel()[:64]
    # The last element of every 1,025-token window is the withheld target.
    return torch.as_tensor(data[take, :-1], device=device), np.asarray(pos)[take]


@torch.no_grad()
def measure(model, device, validation, test, arc, ref):
    train, vp = validation
    tokens, tp = test
    for data in (arc, ref):
        np.testing.assert_array_equal(vp, data["validation"])
        np.testing.assert_array_equal(tp, data["test"][:64])

    net = Decoder(model, device)
    net.basis()
    W = torch.as_tensor(directions(model)[0][1], device=device)
    # Symmetrize and drop the all-ones coordinate for the projected energy N.
    # The forward derivatives below instead take W as a dense tangent.
    z = net.compress(W)[:, 1:, None]
    B, bias, a, power = [net.w[LAYER+"plgatt_layer."+k+"lst"] for k in ("W", "b", "a", "pw")]

    def terms(Q):
        D = Q.mT @ Q
        G = net.gram(D, LAYER)

        def pre(x):
            return B @ net.gram(x, LAYER, rows=True) + bias

        y, J = torch.func.jvp(pre, (D,), (W.expand_as(D),))
        s = torch.sigmoid(y)
        F = power * (y.square()*s + 1.e-9).pow(power-1) * y*s * (2+y*(1-s))
        return G, a @ (F*J), F, J

    # Only validation states determine a row of the calibration matrix.
    h = torch.arange(14, device=device)
    fits = []
    for length in LENGTHS:
        vals = [terms(net.last_inputs(b)[1]) for b in train[:, -length:].split(2)]
        G, T, F, J = map(torch.cat, zip(*vals))
        g, t, f, j = (v.mean(0) for v in (G, T, F, J))
        scores = a.square().sum(1)[:, :, None] * j.square() * (F-f).square().sum(0)
        assert torch.isfinite(scores).all()
        idx = scores.flatten(1).argmax(1)
        if length == 128:
            np.testing.assert_array_equal(idx.cpu(), arc["index"])
        row, col = idx//64, idx%64
        scale = a[h, :, row] * j[h, row, col][:, None]
        fits.append((g, t, row, col, scale, f[h, row, col]))
        del vals, G, T, F, J

    for length in LENGTHS:
        blocks = []
        max_loss_error = 0.
        for b in tokens[:, -length:].split(2):
            state = net.last_inputs(b)
            x, Q, K, V = state[:4]
            last = Q[:, :, -1:]
            jac = net.differential(state, False)[0]
            E = jac.square().sum((-1, -2)).T
            N = (jac @ z).square().sum((-1, -2)).T
            G, T, F, _ = terms(Q)

            def out(g, t):
                return predict(net, x, last, K, V, g.expand_as(t).contiguous(), t)

            q = out(G, T)
            assert (E > 0).all() and ((q.square().mean(-1)-N).abs()/E).max() < 1.e-8
            data = [E, N, (q-out(fits[PRIMARY][0], T)).square().mean(-1)]
            # Use the same dense tangent for the complete generator check.
            # The fixed-map bound in (D.6) applies to the projected path only.
            D = Q.mT @ Q
            _, native_t = torch.func.jvp(lambda d: net.gram(d, LAYER), (D,), (W.expand_as(D),))
            native_q = explicit(net, x, last, K, V, G, native_t)
            for i, (g, t, row, col, scale, f) in enumerate(fits):
                corr = t.expand_as(T).clone()
                corr.transpose(-1, -2)[:, h, col] += (F[:, h, row, col]-f)[..., None]*scale
                for tangent in (t, corr):
                    pred = out(g, tangent)
                    loss = (q-pred).square().mean(-1)
                    data.extend(((pred*q).mean(-1), pred.square().mean(-1), loss))
                    if i == PRIMARY or LENGTHS[i] == length:
                        alt = explicit(net, x, last, K, V, g, tangent)
                        err = ((native_q-alt).square().mean(-1)-loss).abs()/E
                        assert err.max() < 1.e-8
                        max_loss_error = max(max_loss_error, float(err.max()))
            blocks.append(torch.stack(data).cpu())

        arr = torch.cat(blocks, dim=-1).numpy()
        E, N, control = arr[:3]
        # C, P, D index calibration length, rule, head and target.
        C, P, D = np.moveaxis(arr[3:].reshape(len(fits), 2, 3, 14, 64), 2, 0)
        assert np.isfinite(arr).all() and np.max(abs((2*C-P)-(N-D))/E) < 1.e-9
        if length == 128:
            assert np.max(abs(E/ref["energy"][:, :64]-1)) < 1.e-9
            assert np.max(abs(N-ref["projected"][:, :64])/E) < 1.e-9
            for val, k in zip([D[PRIMARY, 0], D[PRIMARY, 1], control], [0, 4, 5]):
                assert np.max(abs(val-arc["loss"][k, :, :64])/E) < 1.e-9
        np.savez_compressed(f"cross{model}_{length}.npz", E=E, N=N, control=control, C=C, P=P, D=D,
                            selected=torch.stack([64*r[2]+r[3] for r in fits]).cpu().numpy(),
                            lengths=LENGTHS, validation=vp, test=tp)
        print(model, length, "maximum loss discrepancy per unit of energy",
              max_loss_error, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", default="cuda:0")
    parser.add_argument("--models", type=int, nargs="+", choices=range(1, 6), default=range(1, 6))
    args = parser.parse_args()
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    validation = panel("validation", args.device)
    test = panel("test", args.device)
    for model in args.models:
        with np.load(f"readout{model}.npz") as arc, np.load(f"prefix{model}.npz") as ref:
            measure(model, args.device, validation, test, arc, ref)
