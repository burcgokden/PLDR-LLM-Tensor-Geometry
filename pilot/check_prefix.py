"""Reconstruct the prefix-dependent and diagonal comparisons using NumPy only."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

import csv

import numpy as np

from directions import directions


def write_rows(name, rows):
    with open(name, "w", newline="", encoding="utf-8") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def load(model):
    with np.load(f"prefix{model}.npz") as z:
        a = dict(z)
    assert a["model"] == model
    assert all(np.isfinite(v).all() for v in a.values())
    for k in ("energy", "projected", "loss", "inner", "predicted"):
        assert a[k].shape == (14, 464)
    for k in ("manual_loss", "native_loss", "cross", "centered"):
        assert a[k].shape == (14, 64)
    assert all((a[k] >= 0).all() for k in
               ("loss", "manual_loss", "native_loss", "predicted", "centered"))
    E, N = a["energy"], a["projected"]
    assert np.all((0 < N) & (N <= E))
    np.testing.assert_allclose(a["trace"], np.trace(directions(model)[0][1], axis1=1, axis2=2),
                               rtol=1.e-9, atol=1.e-12)
    with np.load(f"panels{model}.npz") as z:
        np.testing.assert_array_equal(a["validation"], z["validation"])
        np.testing.assert_array_equal(a["test"][:64], z["test"])
    with np.load(f"offsets{model}.npz") as z:
        np.testing.assert_array_equal(a["test"], z["positions"].reshape(-1, 2))
        refs = {k: z[k].transpose(1, 0, 2).reshape(14, -1) for k in ("energy", "projected")}
        for key, ref in refs.items():
            np.testing.assert_allclose(a[key], ref, rtol=1.e-9, atol=0.)
        discrepancy = abs(N/refs["projected"]-1).max()
    with np.load(f"calls{model}.npz") as z:
        for key in ("energy", "projected"):
            np.testing.assert_allclose(a[key][:, :64], z[key], rtol=1.e-9, atol=0.)
    # Avoid a relative test on a nearly zero difference. Scale by native energy.
    residual = N - 2*a["inner"] + a["predicted"] - a["loss"]
    assert np.max(abs(residual)/E) < 1.e-12
    assert (a["cross"]**2 <= N[:, :64]*a["centered"]*(1+1.e-12)).all()
    with np.load(f"ranktwo{model}.npz") as z:
        np.testing.assert_allclose([N[:, :64].sum(1), a["centered"].sum(1)/63],
                                   z["energies"][[1, 3]], rtol=1.e-9, atol=0.)
    print("Model", model, "maximum relative discrepancy", discrepancy)
    return a


def gains(data, panel):
    e, n, loss = (data[k][:, panel].sum(1) for k in ("energy", "projected", "loss"))
    return e, n/e, (n-loss)/e


def diagonal(data, nu):
    # Analytic expectations, with common RMS scaling on vocabulary coordinates.
    e, q = (data[k][:, :64].sum(1) for k in ("energy", "projected"))
    u, v = (data[k].sum(1) for k in ("cross", "centered"))
    a = data["trace"]
    den = 2*e + nu*v
    g = (2*q + nu*(2*a*u-a*a*q))/den
    opt = (4*q + 4*nu*a*u + nu**2*a*a*v)/((2+nu*a*a)*den)
    # At the native output q, loss in the mean direction is ||r-aq||^2.
    np.testing.assert_allclose(g, 1-(2*(e-q)+nu*(v-2*a*u+a*a*q))/den, rtol=0., atol=1.e-13)
    # Completing the square gives the improvement from optimizing the output.
    delta = nu**2*a*a*(v - 2*a*u + a*a*q)/((2+nu*a*a)*den)
    np.testing.assert_allclose(opt-g, delta, rtol=0., atol=1.e-13)
    assert np.all(g <= opt + 1.e-13) and np.all(opt <= 1+1.e-13)
    return g, opt


def row_data(model, ref):
    with np.load(f"rows{model}.npz") as raw:
        a = dict(raw)
    for key in ("model", "validation", "test"):
        np.testing.assert_array_equal(a[key], ref[key])
    assert all(np.isfinite(v).all() for v in a.values())
    assert a["scores"].shape == (14, 64) and np.all(a["scores"] >= 0)
    np.testing.assert_array_equal(a["indices"], np.stack(
        [directions(model)[1], a["scores"].argmax(axis=1)], axis=1))
    for key in ("native", "baseline", "alignment", "variation"):
        assert a[key].shape == (14, 464) and np.all(a[key] >= 0)
    for k, other in (("native", "projected"), ("baseline", "loss")):
        assert np.max(abs(a[k]-ref[other])/ref["energy"]) < 1.e-9
    return a


def scales(E, N, C, P, loss):
    """Fitted bounds and three additive losses, one row per head."""
    assert (E >= 0).all() and (P >= 0).all() and (C[P == 0] == 0).all()
    den = E.sum(1)
    if (den <= 0).any():
        raise ValueError("Gain needs positive total energy for every head")
    weight = P.sum(1)
    s = np.divide(C, P, out=np.zeros_like(C), where=P > 0)
    b = np.divide(C.sum(1), weight, out=np.zeros_like(weight), where=weight > 0)
    vals = np.stack([N.sum(1), (N-loss).sum(1), b*C.sum(1), (s*C).sum(1),
                     (np.maximum(s, 0)*C).sum(1), weight*(b-1)**2,
                     (P*(s-b[:, None])**2).sum(1), (N-s*C).sum(1)])/den
    R, g, head, call, pos, *gaps = vals
    np.testing.assert_allclose(gaps, [head-g, call-head, R-call], rtol=0, atol=1.e-12)
    assert min(np.min(gaps), pos.min(), (call-pos).min()) >= -1.e-12
    return den, vals


def diagnostics(models, data):
    unit = np.ones((1, 2))
    zero = np.zeros_like(unit)
    np.testing.assert_equal(scales(unit, unit, zero, zero, unit)[1][:, 0],
                            [1, 0, 0, 0, 0, 0, 0, 1])
    with np.testing.assert_raises(ValueError):
        scales(zero, zero, zero, zero, zero)
    runs = [row_data(m, a) for m, a in enumerate(models, 1)]
    choices, fits, summary = [], [], []
    for m, a in enumerate(runs, 1):
        for h, (j, k) in enumerate(a["indices"], 1):
            choices.append(dict(model=m, head=h, alignment=j+1, variation=k+1,
                                alignment_score=a["scores"][h-1, j],
                                variation_score=a["scores"][h-1, k]))
    for count in (64, 464):
        arrays = [data[k][:, :count].astype(np.longdouble)
                  for k in ("energy", "projected", "inner", "predicted", "loss")]
        E, vals = scales(*arrays)
        assert (arrays[3] > 0).all()
        names = ("native", "gain", "head_scale", "call_scale", "nonnegative",
                 "common_gap", "variation_gap", "orthogonal_gap")
        for m in range(5):
            sl = slice(14*m, 14*m+14)
            for h in range(15):
                sel = sl if h == 0 else slice(14*m+h-1, 14*m+h)
                pool = np.average(vals[:, sel], axis=1, weights=E[sel])
                fits.append(dict(model=m+1, head=h or "pool", calls=count,
                                 negative=int((arrays[2][sel] < 0).sum()),
                                 **dict(zip(names, map(float, pool)))))
        gains_by_rule = {"baseline": vals[1]}
        for key in ("alignment", "variation"):
            losses = np.concatenate([a[key][:, :count] for a in runs])
            gains_by_rule[key] = (arrays[1]-losses).sum(1)/E
        for name, g in gains_by_rule.items():
            delta = g-vals[1]
            summary.append(dict(calls=count, rule=name, median=float(np.median(g)),
                                improved=int((delta > 0).sum()), paired=float(np.median(delta)),
                                model1=float(np.average(g[:14], weights=E[:14]))))
            print(summary[-1])
    write_rows("prefix_scales.csv", fits)
    write_rows("row_choices.csv", choices)
    write_rows("row_summary.csv", summary)


def main():
    models = [load(m) for m in range(1, 6)]
    data = {k: np.concatenate([a[k] for a in models]) for k in models[0]
            if k not in ("model", "test", "validation")}
    E, R, G = gains(data, slice(64))
    error = (data["loss"][:, :64].sum(1)-data["manual_loss"].sum(1))/E
    assert abs(error).max() <= 1.e-12
    native_delta = data["native_loss"].sum(1)/E-(R-G)
    print("Max gain differences, explicit softmax and native base",
          abs(error).max(), abs(native_delta).max())
    print("R, gain and paired loss medians", *map(np.median, (R, G, R-G)))
    print("Positive and above half", sum(G > 0), sum(G > .5),
          "negative calls", (data["projected"][:, :64] < data["loss"][:, :64]).sum())
    records = [dict(model=i//14+1, head=i%14+1, energy=E[i], fresh=R[i],
                    predicted=G[i], native_base=G[i]-native_delta[i]) for i in range(70)]
    grouped = []
    for m in range(5):
        sl = slice(m*14, (m+1)*14)
        grouped.append(dict(model=m+1, median_fresh=np.median(R[sl]),
                            median_gain=np.median(G[sl]), pooled_fresh=np.average(R[sl], weights=E[sl]),
                            pooled_gain=np.average(G[sl], weights=E[sl])))
        print(*grouped[-1].values())
    w = E[:14]/E[:14].sum()
    pair = [0, 3]
    print("Model 1, heads 1 and 4, energy share and loss", w[pair].sum(), w[3],
          w[pair] @ (R-G)[pair], w @ (R-G)[:14])
    panels = []
    for name, cols in [("primary", slice(64)), ("all", slice(None))] + [
            (str(k+1), slice(58*k, 58*(k+1))) for k in range(8)]:
        _, r, g = gains(data, cols)
        panels.append(dict(panel=name, median_fresh=np.median(r), median_gain=np.median(g),
                           min_gain=g.min(), above_half=int((g > .5).sum())))
        print(*panels[-1].values())
    for nu in (2, 8, 32, 63):
        g, opt = diagonal(data, nu)
        for j, row in enumerate(records):
            row[f"diagonal_{nu}"] = g[j]
            row[f"optimal_{nu}"] = opt[j]
        print("Diagonal", nu, "median, minimum, above half, optimum median, M4 H10",
              np.median(g), g.min(), sum(g>.5), np.median(opt), g[51])
    diagnostics(models, data)
    write_rows("prefix_heads.csv", records)
    write_rows("prefix_models.csv", grouped)
    write_rows("prefix_panels.csv", panels)


if __name__ == "__main__":
    main()
