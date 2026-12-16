"""Refit on one call per article and compare output maps and input supports.

Run after transfer.py and call_energy.py in the directory with the pinned
checkpoints. Save only positions and numerical summaries for offline checks.
"""
import argparse
import re

import numpy as np
import pyarrow.parquet as pq
import torch

from directions import directions, unpack
from response import contexts, Decoder


def inputs(split, device):
    windows, pairs = contexts(split)
    indices = np.arange(len(windows)).reshape(-1, 8).T.ravel()[:64]
    positions = np.array([pairs[j] for j in indices])
    articles, first = np.unique(positions[:, 0], return_index=True)
    # The initial pass visits every eligible article in order.
    np.testing.assert_array_equal(first, np.arange(len(articles)))
    rows = pq.read_table(split + ".parquet", columns=["text"])["text"].to_pylist()
    titles = [r.strip() for r in rows if re.fullmatch(r"= [^=]+ =", r.strip())]
    tokens = torch.as_tensor(windows[indices, -129:-1], device=device)
    return tokens, positions, {titles[j] for j in articles}


def evaluate(net, tokens, z):
    """Retain common output coordinates for means and axes, QR for right Grams."""
    pieces, axes = [], []
    total = torch.zeros((14, 896, 2079), device=net.dev)
    for ids in tokens.split(2):
        x, q, k, v, _, h = net.last_inputs(ids)

        def head(D):
            g = net.gram(D, "decoder.dec_layers.4.mha1.")
            return (((q[:, :, -1:] @ g @ k.mT) / 8).softmax(-1) @ v).sum((0, 1, 2))

        H = torch.func.jacrev(head, chunk_size=16)(q.mT @ q).movedim(0, 2)
        H = net.compress(H)[..., 1:]
        S = torch.func.jacrev(lambda u: net.post(u, x).sum(0), chunk_size=128)(h)
        B = (net.L @ S.transpose(0, 1)).unflatten(-1, (14, 64)).transpose(1, 2)
        total += (B @ H).sum(0)
        axes.append((B @ (H @ z)).squeeze(-1))
        pieces.append(torch.linalg.qr(B, mode="r").R @ H)
    return (torch.cat(pieces).transpose(0, 1), total / len(tokens),
            torch.cat(axes).transpose(0, 1))


def refit(net, blocks, *, return_axis=False):
    """Repeat the full validation fit on the first call of each article."""
    B = blocks.flatten(1, 2)
    M = B.mT @ B
    x = (torch.arange(2079, device=net.dev) + .1).sin()[None, :, None]
    for _ in range(150):
        v = M @ x
        x = v / torch.linalg.vector_norm(v, dim=1, keepdim=True)
    v = M @ x
    res = torch.linalg.vector_norm(v - x * (v * x).sum(1, keepdim=True), dim=(1, 2))
    assert (res / M.diagonal(dim1=1, dim2=2).sum(1)).max() < 1.e-12
    V = torch.as_tensor(unpack(x.squeeze(-1).cpu().numpy()), device=net.dev)
    w, U = torch.linalg.eigh(V)
    idx = w.abs().topk(2).indices
    U = U.gather(2, idx[:, None, :].expand(-1, 64, -1))
    P = U @ U.mT
    A = P @ V @ P
    D = P @ (torch.ones_like(P) / 64) @ P
    den = D.square().sum((1, 2), keepdim=True)
    A -= D * ((A * D).sum((1, 2), keepdim=True) / den.where(den > 0, 1.))
    W = A / torch.linalg.vector_norm(A, dim=(1, 2), keepdim=True)
    sv = torch.linalg.svdvals(W)
    assert sv[:, 1].min() > 1.e-6 and sv[:, 2].max() < 1.e-10
    coords = net.compress(W)
    assert coords[:, 0].abs().max() < 1.e-11
    direction = coords[:, 1:, None]
    return (direction, V.cpu().numpy()) if return_axis else direction


def bounds(blocks, threshold):
    """Compute the expensive cuts only when the first does not separate both fits."""
    F = torch.as_tensor(unpack(blocks.flatten(0, 1).cpu().numpy()), device=blocks.device)
    F = F / torch.linalg.vector_norm(F)
    Y = F.transpose(0, 1).flatten(1)
    d = torch.linalg.eigvalsh(Y @ Y.T)
    assert abs(float(d.sum()) - 1) < 1.e-11
    cut = float(d[-1] + .5 * d[-2])
    if cut < threshold:
        return [cut] + [np.nan] * 7

    # Reshape sum_i vec(F_i) vec(F_i)^T into X -> sum_i F_i X F_i^T.
    rows = F.flatten(1)
    M = (rows.T @ rows).reshape(64, 64, 64, 64).transpose(1, 2).reshape(4096, 4096)
    assert torch.linalg.vector_norm(M - M.T) < 1.e-12
    power = 1.5 * float(torch.linalg.vector_norm(torch.linalg.matrix_power(M, 8)))**.125
    a, V = torch.linalg.eigh((M + M.T) / 2)
    Z = V[:, -1].view(64, 64)
    if Z.trace() < 0:
        Z = -Z
    assert torch.linalg.vector_norm(Z - Z.T) < 1.e-11
    r = torch.linalg.eigvalsh((Z + Z.T) / 2)
    beta = float(torch.maximum(a[-2].abs(), a[0].abs()))
    assert r.min() > 0 and a[-1] > beta
    return [cut, power, float(a[-1]), beta, *r[-3:].flip(0).tolist(), float(r[0])]


def squared_norm(x):
    return x.square().sum((-1, -2))


@torch.no_grad()
def measure(model, device, validation, nv, test, nt, positions):
    net = Decoder(model, device)
    net.basis()
    W = torch.as_tensor(directions(model)[0][1], device=device)
    z = net.compress(W)[:, 1:, None]
    V, A, Y = evaluate(net, validation, z)
    w = refit(net, V[:, :nv])
    del V
    J, B, Z = evaluate(net, test, z)
    energy = squared_norm(J)
    with np.load(f"calls{model}.npz") as arc:
        # calls uses the index among eligible articles. Positions use corpus IDs.
        groups = np.unique(positions["test"][:, 0], return_inverse=True)[1]
        np.testing.assert_array_equal(groups, arc["article"])
        np.testing.assert_allclose(energy.cpu(), arc["energy"], rtol=1.e-9, atol=0)
        np.testing.assert_allclose(Z.square().sum(-1).cpu(), arc["projected"],
                                   rtol=1.e-9, atol=0)
    refitted = (J @ w[:, None]).square().sum((-1, -2))
    # Each axis is fixed across calls. Fit its scalar separately on every test call.
    axes = []
    for vectors in (Y, Z):
        _, u = torch.linalg.eigh(vectors @ vectors.mT)
        y = vectors.mT @ u[:, :, -1:]
        y = y / torch.linalg.vector_norm(y, dim=(1, 2), keepdim=True)
        axes.append(squared_norm(Z @ y) / len(test))

    cuts = []
    for n in (len(test), nt):
        low = torch.minimum(refitted[:, :n].sum(1), squared_norm(Z[:, :n]))
        low = low / energy[:, :n].sum(1)
        cuts.append([bounds(J[h, :n], float(low[h])) for h in range(14)])
    np.savez_compressed(f"panels{model}.npz", **positions, cuts=np.array(cuts),
                        refitted=refitted.cpu().numpy(), axes=torch.stack(axes).cpu().numpy(),
                        test_mean_sq=squared_norm(B).cpu().numpy(),
                        shift_sq=squared_norm(A - B).cpu().numpy())
    print("Wrote panel checks for model", model, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", default="cuda:0")
    parser.add_argument("--models", type=int, nargs="+", default=list(range(1, 6)))
    args = parser.parse_args()
    torch.set_num_threads(1)
    torch.set_default_dtype(torch.float64)
    validation, vp, va = inputs("validation", args.device)
    test, tp, ta = inputs("test", args.device)
    assert (len(va), len(ta)) == (59, 58) and va.isdisjoint(ta)
    for model in args.models:
        measure(model, args.device, validation, len(va), test, len(ta),
                dict(validation=vp, test=tp))
