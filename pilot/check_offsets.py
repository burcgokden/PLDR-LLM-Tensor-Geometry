"""Check offset panels, replacements and validation and test competitors offline.

All arrays come from offset_panels.py or the primary pilot. This checks
identities and stored measurements. It does not rerun the decoder or certify
the leading eigenpair from the full test differential.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

import csv

import numpy as np


def write_rows(name, rows):
    with open(name, "w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def measurements():
    """Return arrays indexed by order, model, head and article, in that order."""
    total, projected = [], []
    for model in range(1, 6):
        with np.load(f"offsets{model}.npz") as z, np.load(f"panels{model}.npz") as base, \
                np.load(f"calls{model}.npz") as primary:
            assert z["model"] == model and z["fit_calls"] == 64
            pos = z["positions"]
            assert pos.shape == (8, 58, 2) and pos.dtype.kind in "iu"
            assert len(set(pos[0, :, 0])) == 58 and (pos[:, :, 0] == pos[0, :, 0]).all()
            assert (np.diff(pos[:, :, 1], axis=0) > 0).all() and (pos[:, :, 1] >= 1024).all()
            if model == 1:
                positions = pos
                last = {a: t for a, t in base["test"]}
                assert min(t - last[a] for a, t in pos[-1]) == 131
            np.testing.assert_array_equal(pos, positions)
            np.testing.assert_array_equal(pos.reshape(-1, 2)[:64], base["test"])
            for field, bucket in (("energy", total), ("projected", projected)):
                values = z[field]
                assert values.shape == (8, 14, 58) and np.isfinite(values).all()
                first = values.transpose(1, 0, 2).reshape(14, -1)[:, :64]
                np.testing.assert_allclose(first, primary[field], rtol=1.e-9, atol=0.)
                bucket.append(values)
    e, n = np.stack(total, axis=1), np.stack(projected, axis=1)
    assert (e > 0).all() and ((n >= 0) & (n <= e)).all()
    return positions, e, n


def summary(order, e, n):
    fractions = n.sum(-1) / e.sum(-1)
    m, h = np.unravel_index(fractions.argmin(), fractions.shape)
    return dict(order=order, calls=e.shape[-1], median=np.median(fractions),
                minimum=fractions[m, h], model=m+1, head=h+1,
                above_half=np.count_nonzero(fractions > .5))


def compare(z, i, energy, projected, positions):
    order, head = z["order"][i], z["head"][i]
    e, n = (a[order-1, 2, head-1] for a in (energy, projected))
    refit = z["refitted"][i]
    assert ((0 <= refit) & (refit <= e)).all()
    V, p = z["axis"][i], z["leading"][i]
    assert 0 < p <= 1 and 0 <= z["residual"][i] < 1.e-11
    assert abs(V.sum()) < 1.e-11 and np.linalg.norm(V - V.T) < 1.e-12
    assert abs(np.linalg.norm(V)-1) < 1.e-12
    theta, U = np.linalg.eigh(V)
    j, k = np.argsort(abs(theta))[::-1][:2]
    a, b = theta[j], theta[k]
    B1, B2 = a*np.outer(U[:, j], U[:, j]), b*np.outer(U[:, k], U[:, k])
    scale2 = 2*a*a + b*b
    blocks = z["blocks"][i]
    np.testing.assert_allclose(blocks, np.stack([B1+B2, B1])/np.sqrt(scale2),
                               rtol=0., atol=1.e-12)
    np.testing.assert_array_equal(np.linalg.matrix_rank(blocks, tol=1.e-11), [2, 1])
    assert abs(np.linalg.norm(blocks)-1) < 1.e-12
    # The denominator for the two-copy response is twice the stored energy.
    numerator = (z["output"][i]**2).sum(-1)/2
    forward = z["forward"][i]
    assert np.isfinite(numerator).all() and ((0 <= numerator) & (numerator <= e)).all()
    np.testing.assert_allclose(forward, numerator, rtol=1.e-7, atol=0.)
    gain = numerator.sum() / e.sum()
    delta = abs(gain - forward.sum()/e.sum())
    lower = p*scale2/2
    assert delta < 1.e-14 and lower <= gain + 1.e-12 and gain <= p + 1.e-12
    t = int(e.argmax())
    article, target = positions[order-1, t]
    return dict(order=order, model=3, head=head, fit64=n.sum()/e.sum(),
                test_rank3=gain, fit59=refit.sum()/e.sum(), leading=p,
                theta1=a, theta2=b, lower=lower, forward_abs_gap=delta,
                top_article=article, top_target=target, energy_share=e[t]/e.sum(),
                own_fraction=n[t]/e[t], without_top=(n.sum()-n[t])/(e.sum()-e[t]),
                equal_calls=(n/e).mean())


def paired(z, index, reference, known):
    """Check fresh outputs by two derivative routes and all reused calls."""
    e, n, f = (z[k][index] for k in ("energy", "projected", "forward"))
    assert e.shape == (58,) and n.shape == f.shape == (len(known), 58)
    assert (e > 0).all() and ((0 <= n) & (n <= e)).all()
    np.testing.assert_allclose(e, reference, rtol=1.e-9, atol=0.)
    np.testing.assert_allclose(n, f, rtol=1.e-7, atol=0.)
    for row, values in zip(n, known):
        if values is not None:
            valid = np.isfinite(values)
            np.testing.assert_allclose(row[valid], values[valid], rtol=1.e-7, atol=0.)
    result = n.sum(1)/e.sum()
    assert np.max(abs(result-f.sum(1)/e.sum())) < 1.e-14
    return e, n, result


def sensitivity(positions, e, n):
    from panel_sensitivity import REPLACEMENTS, minimum_ratio, rank_three, replacement_indices

    cols = np.arange(58)
    rows = []
    for m in range(5):
        with np.load(f"matched{m+1}.npz") as z:
            assert z["model"] == m+1 and z["fit_calls"] == 64
            np.testing.assert_array_equal(z["positions"], positions)
            other = z["projected"]
            assert other.shape == (8, 14, 58) and ((0 <= other) & (other <= e[:, m])).all()
        for h in range(14):
            E, N, B = e[:, m, h], n[:, m, h], other[:, h]
            low, _ = minimum_ratio(N, E)
            neg, _ = minimum_ratio(-N, E)
            gap, idx = minimum_ratio(N, E, B)
            assert 0 <= low <= -neg <= 1
            primary = B.ravel()[:64].sum()/E.ravel()[:64].sum()
            rows.append(dict(model=m+1, head=h+1, minimum=float(low), maximum=float(-neg),
                             above_half=int(2*low > 1), primary_rank3=primary,
                             least_difference=float(gap)))
            if (m, h) == (0, 2):
                with np.load("mixed1.npz") as z, np.load("panels1.npz") as base:
                    assert z["head"] == h+1
                    np.testing.assert_array_equal(z["orders"], idx+1)
                    np.testing.assert_array_equal(z["fit_positions"], base["validation"][:59])
                    # Reconstruct the 59-call direction from its validation axis.
                    V = z["axis59"]
                    assert V.shape == (64, 64) and abs(np.linalg.norm(V)-1) < 1.e-12
                    np.testing.assert_allclose(V, V.T, rtol=0., atol=1.e-12)
                    blocks = rank_three(V)
                    plane = blocks[0]
                    P = plane @ np.linalg.pinv(plane, rcond=1.e-11)
                    D = P @ np.full_like(P, 1/64) @ P
                    X = plane - D*((plane*D).sum()/(D*D).sum())
                    np.testing.assert_allclose(X/np.linalg.norm(X), z["width59"],
                                               rtol=0., atol=1.e-10)
                    _, _, vals = paired(z, (), E[idx, cols],
                                        [N[idx, cols], B[idx, cols], None, None])
                    np.testing.assert_allclose(vals, [.669987, .704579, .642728, .682873],
                                               rtol=0., atol=5.e-7)
                    assert abs(vals[0]-vals[1]-float(gap)) < 1.e-13
                    write_rows("mixed_summary.csv",
                               [dict(model=1, head=3, fit_calls=k, two_bits=x,
                                     rank3=y, difference=x-y)
                                for k, x, y in [(64, *vals[:2]), (59, *vals[2:])]])
    assert [sum(r["above_half"] for r in rows if r["model"] == m)
            for m in range(1, 6)] == [10, 14, 5, 14, 14]
    good = [r["least_difference"] for r in rows if r["least_difference"] > 0]
    assert len(good) == 69
    medians = [np.median([r[k] for r in rows]) for k in ("minimum", "maximum", "primary_rank3")]
    np.testing.assert_allclose(medians+[min(good)], [.753416, .931562, .685314, .017925],
                               rtol=0., atol=1.e-6)
    write_rows("panel_bounds.csv", rows)

    changes = []
    with np.load("swaps3.npz") as z, np.load("witnesses3.npz") as old:
        np.testing.assert_array_equal(z["cases"], REPLACEMENTS)
        np.testing.assert_array_equal(z["blocks"], old["blocks"])
        np.testing.assert_array_equal(z["fit_positions"], old["refit_positions"])
        for k, case in enumerate(REPLACEMENTS):
            order, head, article, prev, new = case
            idx, a = replacement_indices(positions, case)
            np.testing.assert_array_equal(z["orders"][k], idx+1)
            E, N = e[:, 2, head-1], n[:, 2, head-1]
            x, y = old["refitted"][k], (old["output"][k]**2).sum(-1)/2
            shared = cols != a
            denom = E[order-1].sum()
            energy, values, result = paired(z, k, E[idx, cols],
                [N[idx, cols], np.where(shared, x, np.nan), np.where(shared, y, np.nan)])
            before = (x-y).sum()/denom
            removed = (x-y)[a]/denom
            added = (values[1, a]-values[2, a])/denom
            ratio = energy.sum()/denom
            assert abs(before-removed+added-(result[1]-result[2])*ratio) < 1.e-13
            changes.append(dict(model=3, order=order, head=head, article=article, old=prev,
                                new=new, new_order=idx[a]+1, fit64=result[0], fit59=result[1],
                                test_rank3=result[2], original_gap=before, removed=removed,
                                added=added, energy_ratio=ratio, new_gap=result[1]-result[2]))
    np.testing.assert_allclose([changes[1][k] for k in ("fit64", "fit59", "test_rank3")],
                               [.4386449, .4579176, .4829374], rtol=0., atol=5.e-8)
    write_rows("replacements.csv", changes)
    print("Checked the common-panel bounds, matched inputs and two single-target replacements.")


def main():
    positions, e, n = measurements()
    sensitivity(positions, e, n)
    rows = [summary(j+1, a, b) for j, (a, b) in enumerate(zip(e, n))]
    # Concatenate the 464 calls separately within each head.
    pooled = [x.transpose(1, 2, 0, 3).reshape(5, 14, -1) for x in (e, n)]
    rows.append(summary("all", *pooled))
    assert [r["above_half"] for r in rows] == [70, 70, 70, 70, 69, 70, 70, 69, 70]
    assert all(r["model"] == 3 for r in rows[:8])
    assert [r["head"] for r in rows[:8]] == [1, 13, 13, 5, 13, 5, 5, 5]
    for field, expected in (
            ("median", [87.38, 87.71, 87.19, 87.62, 87.61, 86.92, 87.27, 87.40, 87.69]),
            ("minimum", [51.17, 60.27, 57.05, 60.26, 47.25, 57.96, 55.82, 46.92, 59.98])):
        np.testing.assert_allclose([100*r[field] for r in rows], expected, atol=.005, rtol=0.)

    with np.load("witnesses3.npz") as z, np.load("panels3.npz") as base:
        assert z["model"] == 3 and z["fit_calls"] == 59
        np.testing.assert_array_equal(z["refit_positions"], base["validation"][:59])
        np.testing.assert_array_equal(z["order"], [5, 8])
        np.testing.assert_array_equal(z["head"], [13, 5])
        for k, shape in [("axis", (2, 64, 64)), ("blocks", (2, 2, 64, 64)),
                         ("output", (2, 58, 64)), ("forward", (2, 58)), ("refitted", (2, 58))]:
            assert z[k].shape == shape and np.isfinite(z[k]).all()
        cases = [compare(z, i, e, n, positions) for i in range(2)]
    first, last = cases
    assert first["test_rank3"] < first["fit64"] < first["fit59"]
    assert last["fit64"] < last["lower"] <= last["test_rank3"] < last["fit59"]
    np.testing.assert_allclose([[r[k] for k in ("fit64", "test_rank3", "fit59")] for r in cases],
                               [[.4725366, .4268070, .4755783], [.4692418, .4751385, .4866966]],
                               atol=5.e-8, rtol=0.)
    np.testing.assert_allclose([last[k] for k in ("energy_share", "own_fraction",
                                                  "without_top", "equal_calls")],
                               [.3412, .3060, .5538, .6619], atol=5.e-5, rtol=0.)
    write_rows("offset_summary.csv", rows)
    write_rows("witness_summary.csv", cases)
    print("Checked 32,480 head and call pairs, 8 offset panels and 2 rank-three competitors.")


if __name__ == "__main__":
    main()
