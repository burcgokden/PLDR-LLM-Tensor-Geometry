"""Measure the validation-mean operator path and Gaussian diagonal moments.

Use the checkpoint files and primary and offset archives described in README.md.
No regression or scale fit uses test data. Only the reference and diagnostics
use the native operator at the active head on each test call.
"""
import argparse

import numpy as np
import torch

from directions import directions
from offset_panels import panels
from response import Decoder


LAYER = "decoder.dec_layers.4.mha1."


def centered_outputs(net, residual, heads, slopes):
    """Differentiate the common suffix separately for each active head."""
    mask = torch.eye(heads.shape[1], device=net.dev)[:, None, :, None]
    tangents = (mask * slopes[None]).flatten(2)
    base = heads.flatten(1)

    def one(delta):
        return torch.func.jvp(lambda h: net.post(h, residual), (base,), (delta,))[1]

    logits = torch.vmap(one)(tangents) @ net.w["final_layer.weight"].T
    return logits - logits.mean(-1, keepdim=True)


def attention(last, keys, values, operator):
    p = ((last @ operator @ keys.mT) / 8).softmax(-1)
    return (p @ values).squeeze(-2)


def predict(net, residual, last, keys, values, G, T):
    """All heads use validation means. Perturb the operator externally."""
    base, delta = torch.func.jvp(lambda g: attention(last, keys, values, g), (G,), (T,))
    return centered_outputs(net, residual, base, delta)


def explicit(net, residual, last, keys, values, G, T):
    """Cross-check via the softmax derivative p * (s - E_p s)."""
    p = ((last @ G @ keys.mT) / 8).softmax(-1)
    s = (last @ T @ keys.mT) / 8
    dp = p * (s - (p * s).sum(-1, keepdim=True))
    return centered_outputs(net, residual, (p @ values).squeeze(-2), (dp @ values).squeeze(-2))


@torch.no_grad()
def measure(model, device, fit, test, validation, positions):
    net = Decoder(model, device)
    W = torch.as_tensor(directions(model)[0][1], device=device)
    C = (torch.eye(64, device=device) - 1/64).expand_as(W)

    def generator(D):
        return net.gram(D, LAYER)

    def operators(batch):
        Q = net.last_inputs(batch)[1]
        D = Q.mT @ Q
        return torch.func.jvp(generator, (D,), (W.expand_as(D),))

    # Average derivatives evaluated at the native validation Grams, not at
    # their mean. The output basis below is common to all evaluated prefixes.
    g, t = zip(*(operators(batch) for batch in fit.split(2)))
    G, T = torch.cat(g).mean(0), torch.cat(t).mean(0)

    records, controls = [], []
    for j, batch in enumerate(test.split(2)):
        x, Q, K, V, _, _ = net.last_inputs(batch)
        last, D = Q[:, :, -1:], Q.mT @ Q
        y = predict(net, x, last, K, V, G, T)

        def native(direction):
            base, slope = torch.func.jvp(
                lambda d: attention(last, K, V, generator(d)), (D,), (direction.expand_as(D),))
            return centered_outputs(net, x, base, slope)

        q = native(W)
        records.append(torch.stack([q.square(), (q-y).square(), q*y, y.square()]).mean(-1))
        if 2*j < len(fit):
            r = native(C)
            manual = explicit(net, x, last, K, V, G, T)
            native_base = explicit(net, x, last, K, V, generator(D), T)
            controls.append(torch.stack([q*r, r.square(), (q-manual).square(),
                                         (q-native_base).square()]).mean(-1))
    projected, loss, inner, predicted = torch.cat(records, -1).cpu().numpy()
    cross, centered, manual_loss, native_loss = torch.cat(controls, -1).cpu().numpy()
    with np.load(f"offsets{model}.npz") as arc:
        np.testing.assert_array_equal(positions, arc["positions"])
        energy = arc["energy"].transpose(1, 0, 2).reshape(14, -1)
        ref = arc["projected"].transpose(1, 0, 2).reshape(14, -1)
        np.testing.assert_allclose(projected, ref, rtol=1.e-9, atol=0)
    np.savez_compressed(f"prefix{model}.npz", model=model, validation=validation,
                        test=positions.reshape(-1, 2), trace=W.diagonal(dim1=1, dim2=2).sum(-1).cpu(),
                        energy=energy, projected=projected, loss=loss, inner=inner,
                        predicted=predicted, cross=cross, centered=centered,
                        manual_loss=manual_loss, native_loss=native_loss)
    print("Model", model, "max relative energy discrepancy", abs(projected/ref-1).max(), flush=True)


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
        measure(m, args.device, fit, tokens, vp.reshape(-1, 2)[:64], tp)
