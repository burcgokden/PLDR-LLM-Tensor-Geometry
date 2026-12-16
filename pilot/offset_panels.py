"""Measure all eight test offsets per article with the original validation fit.

Archive only article IDs, positions, numerical factors and energies. Test-fitted
rank-three competitors are separate from both validation fits.
"""
import argparse

import numpy as np
import torch

from article_panels import refit
from directions import directions, unpack
from output_fit import forward_outputs
from response import Decoder, contexts


def panels(split, count):
    windows, meta = contexts(split)
    ids = windows[:, -129:-1].reshape(count, 8, 128).swapaxes(0, 1)
    positions = np.asarray(meta).reshape(count, 8, 2).swapaxes(0, 1)
    assert np.all(np.diff(positions[:, :, 1], axis=0) > 0)
    assert np.all(positions[:, :, 0] == positions[:1, :, 0])
    assert len(np.unique(positions[0, :, 0])) == count
    assert len(np.unique(ids.reshape(-1, 128), axis=0)) == count * 8
    return ids, positions


def derivatives(net, tokens):
    """Shape (heads, articles, compressed output, symmetric input)."""
    blocks = []
    for batch in torch.as_tensor(tokens, device=net.dev).split(2):
        blocks.append(net.differential(net.last_inputs(batch), False)[0])
    return torch.cat(blocks).transpose(0, 1)


def competitor(net, tokens, J, W, h, w59):
    """Fit on test by truncating the repeated leading direction to rank three."""
    flat = J.flatten(0, 1)
    gram = flat.T @ flat / flat.square().sum()
    eigenvalues, axes = torch.linalg.eigh(gram)
    axis = axes[:, -1]
    residual = (gram @ axis - eigenvalues[-1] * axis).norm()
    assert 0 < eigenvalues[-1] and residual < 1.e-11
    V = unpack(axis[None].cpu().numpy())[0]
    theta, U = np.linalg.eigh(V)
    top = np.argsort(np.abs(theta))[::-1][:2]
    B1, B2 = [theta[j] * np.outer(U[:, j], U[:, j]) for j in top]
    scale = np.sqrt(2 * theta[top[0]]**2 + theta[top[1]]**2)
    blocks = np.stack((B1 + B2, B1)) / scale
    # y = A vec(B), where A contains two copies of each Gram row.
    action = torch.as_tensor(blocks.sum(0), device=net.dev)
    action = action - action.mean()
    y = J @ net.compress(action)[1:]
    # Forward mode in vocabulary coordinates evaluates the gain numerator
    # divided by two, matching the single-copy energy in the denominator.
    trial = W.clone()
    trial[h] = action / np.sqrt(2.)
    forward = forward_outputs(net, tokens, trial)[h].square().mean(-1)
    torch.testing.assert_close(forward, y.square().sum(-1)/2, rtol=1.e-7, atol=0.)
    return dict(axis=V, leading=float(eigenvalues[-1]), residual=float(residual),
                blocks=blocks, output=y.cpu().numpy(), forward=forward.cpu().numpy(),
                refitted=(J @ w59[h]).square().sum((-1, -2)).cpu().numpy())


@torch.no_grad()
def measure(model, device, tokens, positions):
    net = Decoder(model, device)
    net.basis()
    W = torch.as_tensor(directions(model)[0][1], device=device)
    w64 = net.compress(W)[:, 1:, None]
    if model == 3:
        validation, vp = panels("validation", 59)
        with np.load("panels3.npz") as base:
            np.testing.assert_array_equal(vp[0], base["validation"][:59])
        w59 = refit(net, derivatives(net, validation[0]))
    totals, retained = [], []
    witnesses = []
    for order, panel in enumerate(tokens, 1):
        J = derivatives(net, panel)
        energy = J.square().sum((-1, -2))
        projected = (J.flatten(1, 2) @ w64).reshape(14, 58, -1).square().sum(-1)
        totals.append(energy.cpu().numpy())
        retained.append(projected.cpu().numpy())
        if order == 1:
            with np.load(f"calls{model}.npz") as base:
                for a, key in [(totals[0], "energy"), (retained[0], "projected")]:
                    np.testing.assert_allclose(a, base[key][:, :58], rtol=1.e-9, atol=0.)
            if model == 3:
                with np.load("panels3.npz") as base:
                    n = (J.flatten(1, 2) @ w59).reshape(14, 58, -1).square().sum(-1)
                    np.testing.assert_allclose(n.cpu(), base["refitted"][:, :58],
                                               rtol=1.e-9, atol=0.)
        if model == 3 and order in (5, 8):
            head = {5: 13, 8: 5}[order]
            fit = competitor(net, panel, J[head-1], W, head-1, w59)
            witnesses.append(dict(order=order, head=head, **fit))
        print("model", model, "offset", order, flush=True)
        del J

    np.savez_compressed(f"offsets{model}.npz", positions=positions, energy=totals,
                        projected=retained, model=model, fit_calls=64)
    if witnesses:
        fields = {k: np.stack([a[k] for a in witnesses]) for k in witnesses[0]}
        np.savez_compressed("witnesses3.npz", model=model, fit_calls=59,
                            refit_positions=vp[0], **fields)


def compare_inputs(net, tokens, W, h, inputs):
    """Recompute each output with fixed inputs, by compressed and forward AD."""
    J = derivatives(net, tokens)[h]
    E = J.square().sum((-1, -2))
    matrices = torch.as_tensor(np.stack(inputs), device=net.dev)
    numer = (J @ net.compress(matrices)[:, 1:].T).square().sum(1).T
    forward = []
    for matrix in matrices:
        trial = W.clone()
        trial[h] = matrix
        forward.append(forward_outputs(net, tokens, trial)[h].square().mean(-1))
    forward = torch.stack(forward)
    torch.testing.assert_close(forward, numer, rtol=1.e-7, atol=0.)
    assert float((forward.sum(1)-numer.sum(1)).abs().max()/E.sum()) < 1.e-14
    return dict(energy=E.cpu().numpy(), projected=numer.cpu().numpy(),
                forward=forward.cpu().numpy())


@torch.no_grad()
def sensitivity(model, device, tokens, positions):
    """Use the primary fit for all matched competitors. Refit only for two examples."""
    from panel_sensitivity import (REPLACEMENTS, action, minimum_ratio, rank_three,
                                   replacement_indices)
    net = Decoder(model, device)
    net.basis()
    V, W = directions(model)[0][:2]
    baseline = torch.as_tensor(W, device=device)
    competitor = torch.as_tensor(np.stack([action(rank_three(v)) for v in V]), device=device)
    measured = [forward_outputs(net, panel, competitor).square().mean(-1).cpu().numpy()
                for panel in tokens]
    with np.load(f"offsets{model}.npz") as z:
        np.testing.assert_array_equal(z["positions"], positions)
        energy, primary = z["energy"], z["projected"]
    np.savez_compressed(f"matched{model}.npz", model=model, fit_calls=64,
                        positions=positions, projected=measured)
    if model in (1, 3):
        validation, vp = panels("validation", 59)
        with np.load(f"panels{model}.npz") as z:
            np.testing.assert_array_equal(vp[0], z["validation"][:59])
        coords, axis = refit(net, derivatives(net, validation[0]), return_axis=True)
        W59 = unpack(coords.squeeze(-1).cpu().numpy())
        a = np.arange(58)
        if model == 3:
            # The two original test-selected B's are frozen, including their scales.
            swapped = []
            with np.load("witnesses3.npz") as z:
                for k, case in enumerate(REPLACEMENTS):
                    order, head = case[:2]
                    assert (z["order"][k], z["head"][k]) == (order, head)
                    h = head-1
                    idx, _ = replacement_indices(positions, case)
                    inputs = [W[h], W59[h], action(z["blocks"][k])]
                    fit = compare_inputs(net, tokens[idx,a], baseline, h, inputs)
                    swapped.append(dict(orders=idx+1, blocks=z["blocks"][k], **fit))
            np.savez_compressed("swaps3.npz", cases=REPLACEMENTS, fit_positions=vp[0],
                                **{k: np.stack([d[k] for d in swapped]) for k in swapped[0]})
        else:
            # Select one test panel against the 64-call pair and keep it for the refit.
            h = 2
            _, idx = minimum_ratio(primary[:,h], energy[:,h], np.stack(measured)[:,h])
            inputs = [W[h], action(rank_three(V[h])), W59[h], action(rank_three(axis[h]))]
            fit = compare_inputs(net, tokens[idx,a], baseline, h, inputs)
            np.savez_compressed("mixed1.npz", head=h+1, orders=idx+1, fit_positions=vp[0],
                                axis59=axis[h], width59=W59[h], **fit)
    print("model", model, "validation-selected competitor and panel sensitivity", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", default="cuda:0")
    parser.add_argument("--models", type=int, nargs="+", default=[1, 2, 3, 4, 5])
    parser.add_argument("--sensitivity", action="store_true",
                        help="Use the existing offset and witness archives for panel changes")
    args = parser.parse_args()
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    panels_test, meta_test = panels("test", 58)
    for i in args.models:
        run = sensitivity if args.sensitivity else measure
        run(i, args.device, panels_test, meta_test)
