"""Compare per-prefix and fixed output vectors on a common vocabulary basis.

Use the pinned inputs and the validation direction and test energies in
transfer*.npz and calls*.npz. Only aggregate products and energies are saved.
"""
import argparse

import numpy as np
import torch as t

from call_energy import panel
from directions import directions
from response import Decoder


def batch(net, state, W):
    """Manual final-layer chain rule in centered vocabulary coordinates.

    Each head sees its own d by d perturbation. H is indexed by example,
    head, output coordinate and the two symmetric input coordinates.
    """
    dev = net.dev
    data = net.w
    p = "decoder.dec_layers.4."
    a = p + "mha1."

    def ln(z, l):
        # Last-axis normalization and its differential at every row.
        d = z.shape[-1]
        C = t.eye(d, device=dev) - 1. / d
        c = z - z.mean(-1, keepdim=True)
        r = (1.e-6 + c.square().mean(-1, keepdim=True)).sqrt()
        u = c / r
        return (net.ln(z, l),
                data[l + ".weight"][:, None] * (C - u[..., None]*u[..., None, :]/d)
                / r[..., None])

    def gate(z, l):
        x, y = (net.affine(z, l + ".gluw" + j) for j in ["1", "2"])
        s = x.sigmoid()
        U, V, L = (data[l + ".gluw" + j + ".weight"] for j in "123")
        J = L @ ((s*(1 + x*(1-s))*y)[..., None]*U + (x*s)[..., None]*V)
        return net.gate(z, l), J

    res, Q, K, V, prob, h = state
    q = Q[:, :, -1]
    # Rowwise derivatives compose before the elementwise power.
    z, J = ln(Q.transpose(-1, -2) @ Q, a + "layernorm1")
    for i in range(8):
        r = a + "reslayerAs." + str(i) + "."
        u, T = gate(z, r + "denseAs.0")
        y, S = gate(u, r + "denseAs.1")
        z, R = ln(z + y, r + "layernormA")
        J = R @ (J + S @ (T @ J))

    def par(key):
        return data[a + "plgatt_layer." + key + "lst"]

    x = par("W") @ z + par("b")
    s = x.sigmoid()
    b = x*x*s + 1.e-9
    m = par("pw")
    deriv = m*b.pow(m-1)*x*s*(2 + x*(1-s))
    outer = par("W").mT @ (deriv * (q.unsqueeze(-2) @ par("a")).mT)
    cov = V.mT @ ((t.diag_embed(prob) - prob.unsqueeze(-1)*prob.unsqueeze(-2)) @ K) / 8
    H = t.einsum("bhil,bhul,bhulv->bhiuv", cov, outer, J)
    # Orthogonal projection to symmetric matrices perpendicular to 11^T.
    H = (H + H.mT) * .5
    H = H - H.mean((-1, -2), keepdim=True)
    HW = (H * W[None, :, None]).sum((-1, -2))
    H = H.flatten(-2)

    # Compose the suffix, then keep each head in the same vocabulary basis.
    u, S = ln(res + net.affine(h, a + "dense"), p + "layernorm1")
    y, T = gate(u, p + "ffn")
    v, R = ln(u + y, p + "layernorm2")
    B = R @ (S + T @ S) @ data[a + "dense.weight"]
    logits = net.affine(v, "final_layer")
    P = logits.softmax(-1)
    out = data["final_layer.weight"] @ B
    out = out.reshape(len(v), -1, 14, 64).transpose(1, 2)
    out = out - out.mean(-2, keepdim=True)
    Y = (out @ HW.unsqueeze(-1)).squeeze(-1)

    # Apply the softmax covariance by centering under the native law.
    T = out - (P[:, None, None, :] @ out)
    H2 = H @ H.mT
    den = ((out.mT @ out) * H2).sum((-1, -2)) / out.shape[-2]
    fden = (((T.mT * P[:, None, None, :]) @ T) * H2).sum((-1, -2))
    fnum = ((Y - (Y*P[:, None, :]).sum(-1, keepdim=True)).square() * P[:, None, :]).sum(-1)
    return Y, den, fnum, fden


@t.no_grad()
def forward_outputs(net, tokens, W):
    """Directional derivatives using forward-mode AD, independently of batch()."""
    dev = net.dev

    def batch(ids):
        x, Q, K, V, _, h = net.last_inputs(t.as_tensor(ids, device=dev))
        D = Q.mT @ Q

        def head(D):
            M = net.gram(D, "decoder.dec_layers.4.mha1.")
            p = (((Q[:, :, -1:] @ M) @ K.mT) / 8).softmax(-1)
            return (p @ V).squeeze(-2)

        _, dh = t.func.jvp(head, (D,), (W.expand_as(D),))
        # Different heads are disjoint up to the head concatenation.
        mask = t.eye(14, device=dev)[:, None, :, None]
        tangents = (mask * dh.unsqueeze(0)).flatten(2)

        def slope(a):
            return t.func.jvp(lambda H: net.post(H, x), (h,), (a,))[1]

        post = t.vmap(slope)(tangents)
        Y = post @ net.w["final_layer.weight"].T
        return Y - Y.mean(-1, keepdim=True)

    return t.cat([batch(tokens[i:i+2]) for i in range(0, len(tokens), 2)], dim=1)


@t.no_grad()
def measure(model, panels, device):
    net = Decoder(model, device)
    W = t.as_tensor(directions(model)[0][1], device=device)

    def evaluate(tokens):
        pieces = [batch(net, net.last_inputs(t.as_tensor(tokens[i:i+2], device=device)), W)
                  for i in range(0, len(tokens), 2)]
        return [t.cat(c).cpu().numpy() for c in zip(*pieces)]

    # Keep outputs in the same basis. Per-call QR factors preserve norms
    # but generally do not preserve products between different calls.
    fit = evaluate(panels[0])[0].mean(0)
    y, den, fisher_num, fisher_den = evaluate(panels[1])
    avg = y.mean(0)
    num = (y*y).mean(-1)
    with np.load(f"calls{model}.npz") as arc:
        for key, computed in (("energy", den.T), ("projected", num.T)):
            np.testing.assert_allclose(computed, arc[key], rtol=1.e-7, atol=0.)
        total = arc["energy"].mean(1)
    if np.any(total <= 0.) or np.any(fisher_den.sum(0) <= 0.):
        raise ArithmeticError("Undefined response fraction")

    # A second path starts at the Gram and uses the native decoder JVP.
    # Both paths share the prefix loader, upstream states and W.
    fixed = forward_outputs(net, panels[0], W).mean(1)
    z = forward_outputs(net, panels[1], W)
    projected = z.square().mean(-1).cpu().numpy()
    np.testing.assert_allclose(projected, num.T, rtol=1.e-7, atol=0.)
    per_call = projected.mean(1)/total
    best = z.mean(1).square().mean(-1).cpu().numpy()/total
    gain = per_call - (z-fixed[:, None]).square().mean((1, 2)).cpu().numpy()/total

    def square(a):
        return np.square(a).mean(-1)

    stats = dict(energy=den.T, projected=num.T, fisher_energy=fisher_den.T,
                 fisher_projected=fisher_num.T, val_sq=square(fit), test_sq=square(avg),
                 cross=(fit*avg).mean(-1), within=square(y-avg).mean(0), shift=square(avg-fit),
                 forward=np.stack([per_call, gain, best]), forward_projected=projected)
    if not all(np.isfinite(value).all() for value in stats.values()):
        raise ArithmeticError("Unresolved output statistic")
    np.savez_compressed(f"output{model}.npz", **stats)
    print(model, "median fractions (per call, validation, test optimum)",
          np.median(stats["forward"], axis=1), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models", nargs="+", type=int, default=range(1, 6))
    parser.add_argument("--device", default="cuda:0")
    args = parser.parse_args()
    t.set_default_dtype(t.float64)
    t.set_num_threads(1)
    panels = [panel(split)[0] for split in ("validation", "test")]
    for model in args.models:
        measure(model, panels, args.device)
