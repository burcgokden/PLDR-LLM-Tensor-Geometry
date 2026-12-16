"""Evaluate two validation-selected one-row corrections to a fixed tangent.

Use the same fit and test calls as prefix_response.py. Native generator
evaluations on test calls supply the scoring reference only.
"""
import argparse

import numpy as np
import torch

from directions import directions
from offset_panels import panels
from prefix_response import LAYER, explicit
from response import Decoder


def push(fun, x, dx):
    return torch.func.jvp(fun, (x,), (dx.expand_as(x),))


def coefficients(net, base):
    """H[h,j,i,k] differentiates output (i,k) against hidden entry (j,k)."""
    B, bias, a, power = [net.w[LAYER+"plgatt_layer."+key+"lst"]
                         for key in ("W", "b", "a", "pw")]
    z = B @ base + bias
    s = torch.sigmoid(z)
    grad = power * (z.square()*s + 1.e-9).pow(power-1) * s*z * (2+z*(1-s))
    H = torch.einsum("hil,hlk,hlj->hjik", a, grad, B)

    def read(x):
        y = B @ x + bias
        return a @ (torch.nn.functional.silu(y)*y + 1.e-9).pow(power)

    dx = base.cos()
    torch.testing.assert_close(torch.einsum("hjik,hjk->hik", H, dx),
                               push(read, base, dx)[1], rtol=1.e-9, atol=1.e-11)
    return H


@torch.no_grad()
def measure(model, device, fit, tokens, validation, test):
    net = Decoder(model, device)
    basis, align = directions(model)
    with np.load(f"ranktwo{model}.npz") as archive:
        np.testing.assert_array_equal(align, archive["indices"])
    W = torch.as_tensor(basis[1], device=device)

    def transform(D):
        return net.gram(D, LAYER, rows=True)

    def whole(D):
        return net.gram(D, LAYER)

    samples = []
    for batch in fit.split(2):
        Q = net.last_inputs(batch)[1]
        D = Q.mT @ Q
        samples.append((*push(transform, D, W), *push(whole, D, W)))
    A, U, G, T = [torch.cat(col) for col in zip(*samples)]
    ubar, fixed, tangent = U.mean(0), G.mean(0), T.mean(0)
    H = coefficients(net, A.mean(0))
    score = ((U-ubar).square().sum(0) * H.square().sum(2)).sum(-1)
    pick = torch.stack([torch.as_tensor(align, device=device), score.argmax(-1)], -1)
    heads = torch.arange(W.shape[0], device=device)[:, None]
    coeff, delta0, choice = [z[heads, pick] for z in (H, ubar, W)]

    records = []
    for batch in tokens.split(2):
        x, Q, K, V, _, _ = net.last_inputs(batch)
        # Batch both policies. Each requires one selected row per head.
        rows = Q.mT.gather(2, pick[None, :, :, None].expand(len(batch), -1, -1, Q.shape[-2])) @ Q
        updated = push(transform, rows, choice)[1] - delta0
        correction = updated.unsqueeze(-2)*coeff

        def apply(g, t):
            return explicit(net, x, Q[:, :, -1:], K, V, g, t)

        predictions = [apply(fixed, tangent)] + [
            apply(fixed, tangent+correction[:, :, j]) for j in (0, 1)]
        q = apply(*push(whole, Q.mT @ Q, W))
        losses = [q.square().mean(-1)] + [(q-y).square().mean(-1) for y in predictions]
        records.append(torch.stack(losses).cpu().numpy())

    native, baseline, alignment, variation = np.concatenate(records, axis=-1)
    with np.load(f"prefix{model}.npz") as ref:
        np.testing.assert_array_equal(ref["test"], test)
        np.testing.assert_array_equal(ref["validation"], validation)
        delta = max(np.max(abs(obs-ref[k])/ref["energy"])
                    for obs, k in [(native, "projected"), (baseline, "loss")])
        assert delta < 1.e-9
    np.savez_compressed(f"rows{model}.npz", model=model, validation=validation, test=test,
                        indices=pick.cpu(), scores=score.cpu(), native=native, baseline=baseline,
                        alignment=alignment, variation=variation)
    print("Model", model, "maximum energy-scaled discrepancy", delta, flush=True)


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
