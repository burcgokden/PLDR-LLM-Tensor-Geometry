"""Reconstruct the readout comparison from the archived per-call losses."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

import numpy as np
from check_prefix import write_rows

RULES = ["mean", "product", "fresh_J", "fresh_F", "one_entry", "native_tangent",
         "linear_D", "linear_A", "linear_dA"]


def check(m):
    with np.load(f"readout{m}.npz") as z, np.load(f"prefix{m}.npz") as ref:
        d = dict(z)
        for key in ("model", "validation", "test"):
            np.testing.assert_array_equal(d[key], ref[key])
        assert d["model"] == m and all(np.isfinite(v).all() for v in d.values())
        E, N = ref["energy"], ref["projected"]
        assert np.all(E > 0) and E.shape == N.shape == (14, 464)
        assert d["loss"].shape == (len(RULES), 14, 464)
        assert d["scores"].shape == (14, 64, 64)
        assert d["fit_values"].shape == (64, 14) and d["test_values"].shape == (464, 14)
        assert d["power"].shape == (14,) and d["native"].shape == N.shape
        assert all(np.all(d[key] >= 0) for key in ("native", "scores", "loss"))
        assert d["linear"].shape == (3, 14)
        for key in ("linear", "index"):
            assert d[key].dtype.kind == "i" and ((0 <= d[key]) & (d[key] < 4096)).all()
        np.testing.assert_array_equal(d["index"], d["scores"].reshape(14, -1).argmax(1))
        errors = [np.max(abs(d["native"]-N)/E), np.max(abs(d["loss"][0]-ref["loss"])/E)]
        assert max(errors) < 1.e-9
        print(m, "native and baseline discrepancies per unit energy", *errors)
    return d, E, N-d["loss"]


def record(model, calls, summary, gains):
    return dict(model=model, calls=calls, summary=summary, **dict(zip(RULES, gains)))


if __name__ == "__main__":
    heads, rows = [], []
    data = [check(m) for m in range(1, 6)]
    for n in (64, 464):
        denominators, savings = [], []
        for m, (d, E, G) in enumerate(data, 1):
            den, num = E[:, :n].sum(1), G[:, :, :n].sum(2)
            denominators.append(den)
            savings.append(num)
            for h, k in enumerate(d["index"]):
                v = d["test_values"][:n, h]
                heads.append(dict(model=m, calls=n, head=h+1, row=k//64+1, column=k%64+1,
                                  exponent=d["power"][h], max_abs=np.max(abs(v)),
                                  positive=np.count_nonzero(v > 0), energy=den[h],
                                  **dict(zip(RULES, num[:, h]/den[h]))))
            rows.append(record(m, n, "pooled", num.sum(1)/den.sum()))
            rows.append(record(m, n, "median", np.median(num/den, axis=1)))
            if m == 1:
                np.testing.assert_array_equal(d["index"][[0, 3]], [39*64+3, 56*64+3])
                expected = ([.394194, .839075, .845000] if n == 64 else
                            [.473187, .834743, .841868])
                np.testing.assert_allclose(num[[0, 4, 5]].sum(1)/den.sum(), expected,
                                           rtol=0., atol=1.e-6)
        den, num = np.concatenate(denominators), np.hstack(savings)
        rows.append(record("all", n, "pooled", num.sum(1)/den.sum()))
        rows.append(record("all", n, "median", np.median(num/den, axis=1)))
    write_rows("readout_heads.csv", heads)
    write_rows("readout_summary.csv", rows)
