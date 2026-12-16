"""Rebuild the article sensitivity, fixed-map and price comparisons offline."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

import csv
import numpy as np


def check_positions(positions, expected):
    """Check target inclusion by position. A gap of 128 also includes the target."""
    first, gaps = {}, []
    assert positions.shape == (64, 2) and positions.dtype.kind in "iu"
    for article, target in positions:
        assert target >= 1024
        if article in first:
            gaps.append(int(target - first[article]))
        else:
            first[article] = target
    n = len(first)
    assert len(set(positions[:n, 0])) == n
    assert gaps == expected
    print(n, "articles, gaps", gaps, "earlier targets in later calls", sum(1 <= g <= 128 for g in gaps))
    return n


def summarize(model, reference):
    with np.load(f"panels{model}.npz") as results, np.load(f"calls{model}.npz") as calls, \
            np.load(f"output{model}.npz") as outputs:
        for name, positions in reference.items():
            np.testing.assert_array_equal(results[name], positions)
        groups = np.unique(reference["test"][:, 0], return_inverse=True)[1]
        np.testing.assert_array_equal(calls["article"], groups)
        energy = calls["energy"]
        assert energy.shape == (14, 64) and (energy > 0).all()
        data = {}
        for fit, numerator in ((64, calls["projected"]), (59, results["refitted"])):
            assert numerator.shape == energy.shape
            assert np.all((numerator >= 0) & (numerator <= energy))
            for n in (64, 58):
                data[f"R_{fit}_{n}"] = numerator[:, :n].sum(1)/energy[:, :n].sum(1)

        mean = energy.mean(1)
        best = results["test_mean_sq"]/mean
        data["validation_map"] = best - results["shift_sq"]/mean
        data["test_map"] = best
        data["validation_axis"], data["test_axis"] = results["axes"]/mean
        # An unrestricted mean includes the chosen input direction. On its
        # orthogonal complement the squared norm of the mean is bounded by Jensen.
        constant = outputs["test_sq"]/mean
        data["map_upper"] = constant + 1 - data["R_64_64"]
        assert np.all((constant <= best) & (best <= data["map_upper"] + 1.e-12))
        assert np.all(data["validation_map"] <= best)
        assert np.all((0 <= data["validation_axis"]) & (data["validation_axis"] <= data["test_axis"]))
        assert np.all((constant <= data["test_axis"]) & (data["test_axis"] <= data["R_64_64"]))

        assert results["cuts"].shape == (2, 14, 8)
        for n, fit, cuts in zip((64, 58), (64, 59), results["cuts"]):
            first, power, top, beta, z1, z2, z3, smallest = cuts.T
            assert np.all(np.isfinite(first)) and np.all((first > 0) & (first <= 1))
            used = first >= np.minimum(data[f"R_64_{n}"], data[f"R_59_{n}"])
            assert np.isfinite(cuts[used]).all() and np.isnan(cuts[~used, 1:]).all()
            assert np.all((top[used] > beta[used]) & (beta[used] >= 0))
            assert np.all((z1[used] >= z2[used]) & (z2[used] >= z3[used]))
            assert np.all((z3[used] >= smallest[used]) & (smallest[used] > 0))
            assert np.all(power[used] >= 1.5*top[used] - 1.e-12)
            cap = np.maximum((z1+z2+z3)**2, (z1+z2)**2 + z1**2)
            refined = (3*beta + (top-beta)*cap)/2
            bound = np.where(used, np.minimum(first, np.minimum(power, refined)), first)
            data[f"cut_{n}"] = first
            data[f"power_{n}"] = power
            data[f"refined_{n}"] = refined
            data[f"margin_{n}"] = data[f"R_{fit}_{n}"] - bound
            for h in np.flatnonzero(used):
                print("model", model, "head", h+1, "calls", n, "cut and spectrum", cuts[h],
                      "cap", cap[h], "refined", refined[h])
        for h in range(14):
            yield dict(model=model, head=h+1, **{k: v[h] for k, v in data.items()})


def main():
    with np.load("panels1.npz") as raw:
        positions = {k: raw[k] for k in ("validation", "test")}
    assert check_positions(positions["validation"], [7, 91, 28, 18, 1344]) == 59
    assert check_positions(positions["test"], [49, 1006, 235, 1822, 212, 597]) == 58
    rows = [row for m in range(1, 6) for row in summarize(m, positions)]
    values = {k: np.array([row[k] for row in rows]) for k in rows[0]}
    for k, a in values.items():
        if k.startswith(("power_", "refined_")):
            continue
        assert a.shape == (70,) and np.isfinite(a).all()
        if k.startswith("R_"):
            assert (a > .5).all() and a.argmin() == 28
        print(k, "median/min/max", np.median(a), a.min(), a.max(), "below zero", sum(a < 0))
    diff = values["R_59_58"] - values["R_64_64"]
    print("paired median/min/max", np.median(diff), diff.min(), diff.max())
    assert sum(values["validation_map"] < 0) == 52 and values["map_upper"].max() < .4605
    for n, fit, closest in ((64, 64, 11), (58, 59, 28)):
        margins = values[f"margin_{n}"]
        assert margins.argmin() == closest and margins.min() > 0
        r = values[f"R_{fit}_{n}"]
        cut = values[f"cut_{n}"]
        combined = np.fmin(cut, values[f"power_{n}"])
        assert sum(r > cut) == 69 and sum(r > combined) == (70 if n == 64 else 69)
    with open("article_panels.csv", "w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({k: v if np.isfinite(v) else "" for k, v in row.items()})


if __name__ == "__main__":
    main()
