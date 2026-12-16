"""Reconstruct the paired gain signs and length controls for both predictors.

The supplied binary64 statistics are summed as dyadic rationals. At the fixed
128-token calibration the sign of every square-root adjustment is exact on
these sums, even when the multiplier is irrational. Magnitudes are rounded.
The optimal signed scale is fitted on test separately per head. It is descriptive.
Run from pilot/ after checking the data manifest.
"""
from fractions import Fraction
from math import sqrt
from statistics import median

import numpy as np

from check_lengths import LENGTHS, PRIMARY, RULES
from check_prefix import write_rows


def total(values):
    assert values.shape == (64,) and values.dtype == np.float64
    return sum(Fraction.from_float(float(x)) for x in values)


def check_gain(energy, native, inner, predicted, loss):
    """Compare the two independently stored numerators before dividing."""
    assert energy > 0 and 0 <= native <= energy and predicted >= 0 and loss >= 0
    if native == 0:
        assert inner == 0 and loss == predicted
    a, b = 2*inner - predicted, native - loss
    assert (a > 0) == (b > 0) and (a < 0) == (b < 0)
    if predicted == 0:
        assert inner == a == b == 0
    else:
        assert (a < 0) == (inner/predicted < Fraction(1, 2))
    return a/energy, abs(a-b)/energy


def half_gain(energy, native, inner, predicted, loss):
    """Evaluate s = sqrt(128/512) exactly and check the strict threshold."""
    s = Fraction(1, 2)
    gain = (2*s*inner - s*s*predicted)/energy
    # Rescale the archive's loss difference independently of the inner product.
    other = (s*(native-loss) + s*(1-s)*predicted)/energy
    assert abs(gain-other) < Fraction(7, 2*10**15)
    if predicted == 0:
        assert gain == 0
    else:
        assert (gain > 0) == (inner/predicted > s/2)
    return gain


def adjusted_sign(length, twice_inner, predicted):
    """Sign of s*(2*c-s*p) for s = sqrt(128/length), using rational inputs.

    With positive c and p, multiply by the positive conjugate 2*c+s*p.
    The other cases must be decided before squaring.
    """
    if length <= 0 or predicted < 0:
        raise ValueError("Expected positive length and nonnegative prediction energy")
    if predicted == 0:
        if twice_inner != 0:
            raise ValueError("Zero prediction energy requires zero inner product")
        return 0
    if twice_inner <= 0:
        return -1
    diff = length * twice_inner**2 - 128 * predicted**2
    return (diff > 0) - (diff < 0)


def check_boundaries():
    """Zero predictions and the two exact break-even scales."""
    e = n = Fraction(1)
    assert check_gain(e, 0, 0, n, n)[0] == -1
    assert adjusted_sign(128, 0, 0) == 0
    assert adjusted_sign(128, 0, n) == -1
    assert adjusted_sign(128, -2*n, n) == -1
    # Neighbouring ratios here round to the same binary64 number.
    eps = Fraction(1, 2**60)
    for length, s in ((128, n), (512, n/2)):
        for sign in (-1, 0, 1):
            assert adjusted_sign(length, s + sign*eps, n) == sign
    assert adjusted_sign(256, Fraction(7, 10), n) == -1
    assert adjusted_sign(256, Fraction(71, 100), n) == 1
    assert check_gain(e, n, 0, 0, n)[0] == half_gain(e, n, 0, 0, n) == 0
    for c in (Fraction(1, 8), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2)):
        p = Fraction(1)
        d = n - 2*c + p
        unit = check_gain(e, n, c, p, d)[0]
        half = half_gain(e, n, c, p, d)
        assert (unit == 0) == (c == Fraction(1, 2))
        assert (half == 0) == (c == Fraction(1, 4))


def verify(length):
    ratios, gains, scales, cosines, shares = [], [], [], [], []
    controls = {rule: [] for rule in RULES}
    signs = {rule: [] for rule in RULES}
    largest = Fraction(0)
    for model in range(1, 6):
        with np.load(f"cross{model}_{length}.npz") as z, np.load(f"panels{model}.npz") as base:
            np.testing.assert_array_equal(z["lengths"], LENGTHS)
            for key in ("validation", "test"):
                np.testing.assert_array_equal(z[key], base[key])
            E, N, C, P, D = (z[key] for key in ("E", "N", "C", "P", "D"))
            assert E.shape == N.shape == (14, 64)
            assert C.shape == P.shape == D.shape == (5, 2, 14, 64)
            for h in range(14):
                e, n = total(E[h]), total(N[h])
                ratios.append(n/e)
                row = {}
                for f, fit in enumerate(LENGTHS):
                    for r, rule in enumerate(RULES):
                        c, p, d = (total(A[f, r, h]) for A in (C, P, D))
                        row[fit, rule], err = check_gain(e, n, c, p, d)
                        largest = max(largest, err)
                        if f != PRIMARY:
                            continue
                        # N uses the projected direction. D uses the dense tangent.
                        # Compare each archived path before counting strict losses.
                        sign = adjusted_sign(length, 2*c, p)
                        assert sign == adjusted_sign(length, n-d+p, p)
                        signs[rule].append(sign)
                        if length == 512:
                            control = half_gain(e, n, c, p, d)
                            assert sign == (control > 0) - (control < 0)
                        else:
                            s = sqrt(fit/length)
                            control = 2*s*float(c/e) - s*s*float(p/e)
                        controls[rule].append(control)
                        if rule == "entry":
                            assert n > 0 and p > 0 and n - 2*c + p > 0
                            scales.append(c/p)
                            cosines.append(float(c) / sqrt(float(n*p)))
                            shares.append((p-c)**2 / (p*(n-2*c+p)))
                gains.append(row)
    assert len(gains) == 70 and largest < Fraction(7, 10**15)
    summary = dict(test_tokens=length, fit_tokens=128, calls=64, heads=len(gains),
                   median_R=float(median(ratios)), min_scale=float(min(scales)),
                   median_scale=float(median(scales)), max_scale=float(max(scales)),
                   median_cosine=median(cosines), min_share=float(min(shares)),
                   median_share=float(median(shares)), sqrt_gain=float(median(controls["entry"])),
                   sqrt_negative=signs["entry"].count(-1),
                   max_gain_discrepancy=float(largest))
    for rule in RULES:
        values = [row[128, rule] for row in gains]
        summary[rule] = float(median(values))
        summary[rule+"_negative"] = sum(y < 0 for y in values)
        summary[rule+"_matched"] = float(median(row[length, rule] for row in gains))
    summary["mean_sqrt_gain"] = float(median(controls["mean"]))
    summary["mean_sqrt_negative"] = signs["mean"].count(-1)
    for rule in RULES:
        assert len(signs[rule]) == 70 and 0 not in signs[rule]
        negative = [divmod(k, 14) for k, sign in enumerate(signs[rule]) if sign < 0]
        heads = [(model + 1, head + 1) for model, head in negative]
        assert heads == ([(2, 5), (2, 9), (4, 10)] if length == 1024 else [])
        if heads:
            worst = 100*float(min(controls[rule]))
            np.testing.assert_allclose(worst, -126.08, rtol=0, atol=.005)
            print(length, rule, "negative (model, head)", heads, f"minimum {worst:.2f}%")
    if length == 512:
        assert [k for k, row in enumerate(gains) if row[128, "mean"] >= 0] == [3]
        assert all(row[128, "entry"] < 0 for row in gains) and max(scales) < Fraction(1, 2)
        exception = [100*float(gains[3][128, rule]) for rule in RULES]
        print("Model 1 head 4, mean and one-entry gains (%)", *exception)
        np.testing.assert_allclose(exception, [6.68, -66.38], rtol=0, atol=.005)
        np.testing.assert_allclose([summary[k] for k in ("min_scale", "median_scale", "max_scale",
                                    "median_cosine", "median_share")],
                                   [.25826, .42516, .49064, .99760, .99725], rtol=0, atol=5e-6)
        for rule, expected in zip(RULES, (84.65, 85.47)):
            values = controls[rule]
            assert len(values) == 70 and min(values) > 0
            assert all(row[length, rule] > 0 for row in gains)
            percent = 100*float(median(values))
            np.testing.assert_allclose(percent, expected, rtol=0, atol=.005)
            print(f"512 tokens, {rule}, half scale: 70 positive gains, median {percent:.2f}%")
    return summary


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the sign checks.")
    check_boundaries()
    rows = [verify(length) for length in LENGTHS]
    # Table D.14, with medians taken after summing each head's 64 calls.
    for key, targets in (
            ("sqrt_gain", [83.58, 86.37, 86.05, 85.47, 77.05]),
            ("mean_sqrt_gain", [83.58, 86.37, 86.05, 84.65, 77.05])):
        np.testing.assert_allclose([100*r[key] for r in rows], targets, rtol=0, atol=.005)
    for key in ("sqrt_negative", "mean_sqrt_negative"):
        counts = [r[key] for r in rows]
        assert counts == [0, 0, 0, 0, 3]
        print(key, counts, "out of 70 heads at each length", LENGTHS)
    print("All 700 adjusted signs agree at 128-token calibration. No ties.")
    write_rows("length_scales.csv", rows)
    print("Both gain signs agree for 3,500 head, length and rule combinations.")
    print("Largest absolute discrepancy", max(r["max_gain_discrepancy"] for r in rows))
