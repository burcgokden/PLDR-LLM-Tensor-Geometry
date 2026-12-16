"""Readout-factor diagnostics in Appendix D.5. Run with pinned pilot inputs.

Fit the choices on the 64 primary validation calls, after designing the rule
from the observed model 1 pooled loss. The 464 test calls include
the primary 64. The native tangent and separate factor refreshes are controls.
"""
import argparse

import numpy as np
import torch

from directions import directions
from offset_panels import panels
from prefix_response import LAYER, explicit
from response import Decoder


def scalar_fit(x, target, mean):
    """Choose a scalar input and fit a matrix slope, per head on validation."""
    x = x.flatten(2).transpose(0, 1)
    center = x.mean(1)
    x = x - center[:, None]
    response = target.flatten(2).transpose(0, 1) - mean.flatten(1)[:, None]
    ss = x.square().sum(1)
    # A constant feature gives zero improvement and zero slope.
    denom = torch.where(ss > 0, ss, 1.)
    score = (x.mT @ response).square().sum(2) / denom
    h = torch.arange(len(x), device=x.device)
    k = score.argmax(1)
    slope = ((x[h, :, k].unsqueeze(1) @ response).squeeze(1) / denom[h, k, None]).reshape_as(mean)

    def predict(z):
        return mean + (z.flatten(2)[:, h, k] - center[h, k])[..., None, None] * slope

    return k, predict


@torch.no_grad()
def measure(model, device, fit, test, vp, tp):
    net = Decoder(model, device)
    W = torch.as_tensor(directions(model)[0][1], device=device)
    B, bias, a, power = [net.w[LAYER + "plgatt_layer." + key + "lst"]
                          for key in ("W", "b", "a", "pw")]

    def factors(Q):
        D = Q.mT @ Q
        A, U = torch.func.jvp(lambda x: net.gram(x, LAYER, rows=True), (D,), (W.expand_as(D),))
        G, T = torch.func.jvp(lambda x: net.gram(x, LAYER), (D,), (W.expand_as(D),))
        y, J = B @ A + bias, B @ U
        s = y.sigmoid()
        F = power * (y.square()*s + 1.e-9).pow(power-1) * y*s * (2+y*(1-s))
        torch.testing.assert_close(a @ (F*J), T, rtol=1.e-9, atol=1.e-11)
        return G, T, F, J, y, D, A, U

    validation = [factors(net.last_inputs(ids)[1]) for ids in fit.split(2)]
    G, T, F, J, y, D, A, U = map(torch.cat, zip(*validation))
    base, mean, f, j = (z.mean(0) for z in (G, T, F, J))
    score = a.square().sum(1)[:, :, None] * j.square() * (F-f).square().sum(0)
    idx = score.flatten(1).argmax(1)
    h = torch.arange(len(idx), device=device)
    row, col = idx // 64, idx % 64
    # Column multiplier of the selected scalar. Check the norm used for selection.
    scale = a[h, :, row] * j[h, row, col][:, None]
    deviations = F[:, h, row, col] - f[h, row, col]
    torch.testing.assert_close((deviations[..., None]*scale).square().sum((0, 2)),
                               score[h, row, col], rtol=1.e-12, atol=0.)
    indices, controls = zip(*(scalar_fit(z, T, mean) for z in (D, A, U)))
    records, coordinates = [], []
    for batch in test.split(2):
        x, Q, K, V, _, _ = net.last_inputs(batch)
        native, tangent, fresh, slope, pre, gram, rows, delta = factors(Q)

        def output(g, t):
            return explicit(net, x, Q[:, :, -1:], K, V, g, t)

        q = output(native, tangent)
        # Only one readout derivative per head enters this rule. Its
        # preactivation depends on a weighted combination of generator rows.
        single = mean.expand_as(tangent).clone()
        single.transpose(-1, -2)[:, h, col] += (fresh[:, h, row, col]-f[h, row, col])[..., None]*scale
        proposals = [mean, a @ (f*j), a @ (f*slope), a @ (fresh*j), single, tangent]
        proposals.extend(rule(z) for rule, z in zip(controls, (gram, rows, delta)))
        records.append(torch.stack([q.square().mean(-1)] +
                                   [(q-output(base, t)).square().mean(-1) for t in proposals]).cpu())
        coordinates.append(pre[:, h, row, col].cpu())

    native_energy, *loss = torch.cat(records, -1).numpy()
    with np.load(f"prefix{model}.npz") as ref:
        np.testing.assert_array_equal(ref["test"], tp)
        np.testing.assert_array_equal(ref["validation"], vp)
        err = max(np.max(abs(z-ref[key])/ref["energy"])
                  for z, key in ((native_energy, "projected"), (loss[0], "loss")))
        assert err < 1.e-9
    np.savez_compressed(f"readout{model}.npz", model=model, validation=vp, test=tp,
                        native=native_energy, loss=loss, scores=score.cpu(), index=idx.cpu(),
                        linear=torch.stack(indices).cpu(), power=power[h, row, col].cpu(),
                        fit_values=y[:, h, row, col].cpu(), test_values=torch.cat(coordinates))
    print("Model", model, "largest discrepancy per unit of derivative energy", err, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models", nargs="+", type=int, choices=range(1, 6), default=range(1, 6))
    parser.add_argument("--device", default="cuda:0")
    args = parser.parse_args()
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    val, vp = panels("validation", 59)
    test, tp = panels("test", 58)
    fit = torch.as_tensor(val.reshape(-1, 128)[:64], device=args.device)
    tokens = torch.as_tensor(test.reshape(-1, 128), device=args.device)
    for m in args.models:
        measure(m, args.device, fit, tokens, vp.reshape(-1, 2)[:64], tp.reshape(-1, 2))
