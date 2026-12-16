"""Check paired-length archives and reconstruct the Appendix D.5 tables offline.

All gains are fractions of total derivative energy. The single signed scale
fitted on test is a diagnostic. Only the unscaled rules enter length rankings.
"""
import numpy as np

from check_prefix import write_rows

LENGTHS = (67, 128, 256, 512, 1024)
PRIMARY = LENGTHS.index(128)
RULES = ("mean", "entry")


def load(model):
    records = []
    with np.load(f"prefix{model}.npz") as data:
        ref = dict(data)
    with np.load(f"readout{model}.npz") as data:
        arc = dict(data)
    choices = None
    for length in LENGTHS:
        with np.load(f"cross{model}_{length}.npz") as data:
            a = dict(data)
        assert all(np.isfinite(x).all() for x in a.values())
        np.testing.assert_array_equal(a["lengths"], LENGTHS)
        for source in (ref, arc):
            np.testing.assert_array_equal(a["validation"], source["validation"])
            np.testing.assert_array_equal(a["test"], source["test"][:64])
        for key, count in (("validation", 59), ("test", 58)):
            ids = a[key][:, 0]
            assert a[key].shape == (64, 2)
            assert len(np.unique(ids[:count])) == len(np.unique(ids)) == count
        idx = a["selected"]
        assert idx.shape == (5, 14) and idx.dtype.kind in "iu" and ((0 <= idx) & (idx < 4096)).all()
        if choices is None:
            choices = idx
        np.testing.assert_array_equal(idx, choices)
        np.testing.assert_array_equal(idx[PRIMARY], arc["index"])
        E, N, control, C, P, D = (a[key] for key in ("E", "N", "control", "C", "P", "D"))
        assert E.shape == N.shape == control.shape == (14, 64)
        assert C.shape == P.shape == D.shape == (5, 2, 14, 64)
        assert all(x.dtype == np.float64 for x in (E, N, control, C, P, D))
        assert (E > 0).all() and (N >= 0).all() and (N <= (1+1.e-8)*E).all()
        assert all((x >= 0).all() for x in (D, P, control))
        assert np.max(abs((2*C-P)-(N-D))/E) < 1.e-9
        if length == 128:
            np.testing.assert_allclose(E, ref["energy"][:, :64], rtol=1.e-9, atol=0.)
            assert np.max(abs(N-ref["projected"][:, :64])/E) < 1.e-9
            for val, k in zip([D[PRIMARY, 0], D[PRIMARY, 1], control], [0, 4, 5]):
                assert np.max(abs(val-arc["loss"][k, :, :64])/E) < 1.e-9
        records.append((E, N, control, C, P))
    return choices, records


def summaries(inputs, calls):
    cells, pools, heads = [], [], []
    for j, length in enumerate(LENGTHS):
        records = [data[j] for _, data in inputs]
        E, N, control, C, P = (np.concatenate(col, axis=-2)[..., :calls].sum(-1)
                               for col in zip(*records))
        R = N/E
        assert E.shape == (70,) and (P > 0).all()
        gains = (2*C-P)/E
        assert (R-C**2/P/E).min() > -1.e-8
        for i, fit in enumerate(LENGTHS):
            params = dict(fit_tokens=fit, test_tokens=length, test_calls=calls)
            entry = gains[i, 1]
            row = dict(params, median_energy=np.median(E), median_R=np.median(R),
                       min_R=R.min(), max_entry=entry.max(),
                       max_native_control_loss=(control/E).max())
            for k, tag in enumerate(RULES):
                row[tag] = np.median(gains[i, k])
                row[tag+"_negative"] = int((gains[i, k] < 0).sum())
            # One fitted scale per head across calls, never shared across heads.
            s = fit/length
            c, p = C[i, 1]/E, P[i, 1]/E
            row.update(scaled_entry=np.median(2*s*c-s*s*p), test_scale=np.median(c/p),
                       test_optimum=np.median(c*c/p), test_gap=np.median(R-c*c/p))
            cells.append(row)
            for m, (choices, _) in enumerate(inputs):
                block = slice(14*m, 14*(m+1))
                total = E[block].sum()
                pools.append(dict(params, model=m+1, energy=total, native=N[block].sum()/total,
                                  mean=np.average(gains[i, 0, block], weights=E[block]),
                                  entry=np.average(entry[block], weights=E[block])))
                for h in range(14):
                    t = 14*m+h
                    ell, col = divmod(choices[i, h], 64)
                    heads.append(dict(params, model=m+1, head=h+1, row=ell+1, column=col+1,
                                      energy=E[t], native=R[t], mean=gains[i, 0, t],
                                      entry=entry[t], scaled_entry=2*s*c[t]-s*s*p[t],
                                      test_scale=c[t]/p[t], test_optimum=c[t]**2/p[t]))
        if calls == 64:
            # Strict margins, so ties cannot be counted as wins.
            margins = gains[j] - np.delete(gains, j, axis=0).max(axis=0)
            assert (margins[1] > .0305).all()
            assert np.array_equal(np.flatnonzero(margins[0] <= 0), [3] if length == 256 else [])
            print(length, "strict wins (mean, entry)", (margins > 0).sum(1),
                  "smallest lead", margins.min(1))
    return cells, pools, heads


def main():
    inputs = [load(m) for m in range(1, 6)]
    full = summaries(inputs, 64)
    reduced = summaries(inputs, 58)
    for rows, n in ((full[0], 64), (reduced[0], 58)):
        frozen = [r for r in rows if r["fit_tokens"] == 128]
        assert [(r["mean_negative"], r["entry_negative"]) for r in frozen] == [
            (0, 0), (0, 0), (0, 0), (69, 70), (70, 70)]
        print(n, "frozen entry medians", [r["entry"] for r in frozen])
    # Check both tables to the rounding precision of the printed percentages.
    frozen = [r for r in full[0] if r["fit_tokens"] == 128]
    matched = [r for r in full[0] if r["fit_tokens"] == r["test_tokens"]]

    def percentages(values, expected):
        np.testing.assert_allclose(100*np.array(values), expected, rtol=0, atol=.005)

    percentages([r["median_R"] for r in frozen], [85.33, 87.21, 87.81, 88.69, 89.73])
    percentages([r["mean"] for r in frozen], [75.76, 86.37, 62.91, -72.05, -580.38])
    percentages([r["mean"] for r in matched], [84.21, 86.37, 86.60, 88.07, 88.38])
    long = frozen[LENGTHS.index(512)]
    percentages([long["max_entry"], long["scaled_entry"], long["test_optimum"]],
                [-7.36, 72.48, 88.31])
    assert abs(long["test_scale"] - .4252) < .00005
    assert max(r["max_native_control_loss"] for r in full[0]) < 6.e-7
    matrix = np.array([r["entry"] for r in full[0]]).reshape(5, 5).T
    expected = [[84.21, 65.39, -40.38, -430.67, -1656.16],
                [75.76, 86.37, 62.91, -71.81, -587.97],
                [59.09, 76.97, 86.60, 59.27, -107.53],
                [42.36, 58.07, 76.32, 88.25, 53.02],
                [27.85, 40.80, 56.47, 75.25, 88.66]]
    percentages(matrix, expected)
    print("Largest loss with native tangent", max(r["max_native_control_loss"] for r in full[0]))
    for name, primary, reduced_panel in zip(("summary", "models", "heads"), full, reduced):
        write_rows(f"length_{name}.csv", primary+reduced_panel)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
