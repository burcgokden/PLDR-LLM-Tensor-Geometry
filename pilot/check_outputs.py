"""Offline validation for the output fit and binary32 comparisons in Section 9."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

import csv
import numpy as np


def output_metrics(model):
    """Return headwise fractions. Aggregate test calls before taking ratios."""
    with np.load(f"output{model}.npz") as raw, np.load(f"calls{model}.npz") as calls:
        for key in ("projected", "energy", "fisher_projected", "fisher_energy",
                    "forward_projected"):
            assert raw[key].shape == (14, 64)
            assert np.all(np.isfinite(raw[key])) and np.all(raw[key] >= 0)
        for key in ("val_sq", "test_sq", "cross", "within", "shift"):
            assert raw[key].shape == (14,) and np.all(np.isfinite(raw[key]))
        assert raw["forward"].shape == (3, 14)
        diffs = []
        for key, reference in (("projected", "projected"), ("energy", "energy"),
                               ("forward_projected", "projected")):
            assert np.all(calls[reference] > 0)
            np.testing.assert_allclose(raw[key], calls[reference], rtol=1e-7, atol=0)
            diffs.append(np.max(abs(raw[key]/calls[reference]-1), axis=1))
        energy = raw["energy"].mean(1)
        fisher = raw["fisher_energy"].sum(1)
        if np.any(energy <= 0) or np.any(fisher <= 0):
            raise ArithmeticError("Undefined energy fraction")
        projected = raw["projected"].mean(1)/energy
        kl = raw["fisher_projected"].sum(1)/fisher
        gain = (2*raw["cross"]-raw["val_sq"])/energy
        best = raw["test_sq"]/energy
        within, shift = raw["within"]/energy, raw["shift"]/energy
        assert np.all(within >= 0) and np.all(shift >= 0)
        assert np.all(kl <= 1+1e-10) and np.all(projected <= 1+1e-10)
        np.testing.assert_allclose(np.stack((projected-best, best-gain)),
                                   [within, shift], rtol=1e-10, atol=1e-13)
        triple = np.stack((projected, gain, best))
        np.testing.assert_allclose(raw["forward"], triple, rtol=1e-7, atol=1e-12)
        return dict(output_fraction=projected, validation_constant_gain=gain,
                    test_constant_gain=best, output_variance_loss=within,
                    output_mean_shift_loss=shift, local_kl_fraction=kl,
                    chain_relative_error=np.maximum(diffs[0], diffs[1]),
                    forward_relative_error=diffs[2],
                    forward_max_difference=abs(raw["forward"]-triple).max(0))


def precision_rows(model):
    with np.load(f"binary32_{model}.npz") as data:
        for mode in ("final", "full"):
            a = data[mode]
            assert a.shape == (3, 64) and np.isfinite(a).all() and (a >= 0).all()
            err, tv, count = a
            assert (count <= 14*64*64).all() and (count == np.floor(count)).all()
            assert (tv <= 1).all()
            assert np.all(err[count == 0] == 0) and np.all(tv[count == 0] == 0)
            yield dict(model=model, mode=mode, logit_rms=np.sqrt(err.mean()),
                       mean_tv=tv.mean(), zero_logit_calls=int((err == 0).sum()),
                       mean_changed_entries=count.mean())


def main():
    details = [output_metrics(m) for m in range(1, 6)]
    with open("heads_summary.csv", newline="") as f:
        heads = list(csv.DictReader(f))
    assert len(heads) == 70
    for i, row in enumerate(heads):
        m, h = divmod(i, 14)
        assert (int(row["model"]), int(row["head"])) == (m+1, h+1)
        for key, values in details[m].items():
            np.testing.assert_allclose(float(row[key]), values[h], rtol=1e-10, atol=1e-14)
        np.testing.assert_allclose(float(row["rank_two_fraction"]),
                                   details[m]["output_fraction"][h], rtol=1e-7, atol=0.)
    metrics = {key: np.concatenate([r[key] for r in details]) for key in details[0]}
    for key, x in metrics.items():
        print(key, "median and max", np.median(x), x.max())
    # Fixed numerical benchmarks for the distributed binary64 panel.
    keys = list(metrics)[:6]
    np.testing.assert_allclose([np.median(metrics[k])*100 for k in keys],
        [87.2092975, -.43784108, 2.13012914, 84.42743368, 2.58790985, 87.44280634],
        rtol=0., atol=1.e-5)
    assert np.sum(metrics["validation_constant_gain"] < 0) == 50
    np.testing.assert_array_equal(np.flatnonzero(metrics["local_kl_fraction"] <= .5), [28])
    assert np.all(metrics["output_fraction"] > .5)
    with open("precision32.csv", newline="") as f:
        measured = list(csv.DictReader(f))
    expected = [row for m in range(1, 6) for row in precision_rows(m)]
    assert len(measured) == len(expected)
    for row, reference in zip(measured, expected):
        assert row["mode"] == reference["mode"]
        for k in reference.keys()-{"mode"}:
            np.testing.assert_allclose(float(row[k]), reference[k], rtol=1.e-12, atol=0.)
    print("Checked per-head output losses, local KL and both binary32 paths.")


if __name__ == "__main__":
    main()
