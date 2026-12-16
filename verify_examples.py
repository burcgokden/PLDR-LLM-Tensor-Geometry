"""Recompute the article's synthetic examples with Python 3 and NumPy.

Run: python3 verify_examples.py
These checks exercise finite identities on synthetic data. They use no
model weights and make no claims about the performance of a checkpoint.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


import json
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, comb, floor, fsum, inf, ldexp, log, log1p, log2, nextafter, pi, prod, sqrt
from pathlib import Path
from random import Random
from statistics import NormalDist

import numpy as np

from score_reference import (fit_logit_cache, logit_design, rounded_root, score_rms,
                             score_squared)
from width_controls import (center_differences, compare, designs, diameter_pair,
                            exact_energies, inclusion_gains, labeled_distances,
                            operator_controls, paired_widths, prompt_weights,
                            projected_width, residual_diagnostics, ridge_loss,
                            row_diagnostics, row_factor)


DATA = json.loads(Path(__file__).with_name("examples.json").read_text(encoding="utf-8"))


def check(actual, expected):
    np.testing.assert_allclose(actual, expected, rtol=1e-11, atol=1e-11)


def feature_data(q):
    """Return squared binary-wire lengths and squared distances to the origin."""
    features = q.T
    delta = np.sum((features[:, None] - features[None, :]) ** 2, axis=2)
    return delta, np.sum(features**2, axis=1)


def normalization_offset(epsilon, dtype):
    """Return the finite positive scalar actually used in a floating format."""
    value = np.asarray(epsilon)
    dtype = np.dtype(dtype)
    if value.ndim or value.dtype.kind not in "iuf" or dtype.kind != "f":
        raise ValueError("Expected a real scalar offset and a floating working dtype")
    # Reject both rounding to zero and overflow, but allow positive subnormals.
    with np.errstate(over="ignore", under="ignore", invalid="ignore"):
        offset = value.astype(dtype, copy=False)[()]
    if not np.isfinite(offset) or offset <= 0:
        raise ValueError(f"Expected a finite positive epsilon in {dtype}")
    return offset


def _row_forward(z, gains, shifts, epsilon):
    centered = z - z.mean(axis=1, keepdims=True)
    variance = np.mean(centered**2, axis=1, keepdims=True)
    denom = np.sqrt(variance + epsilon)
    # Multiplying first can underflow even when the final signal is normal.
    return gains * (centered / denom) + shifts, denom


def row_normalize(z, gains, shifts, epsilon=1e-6):
    """Use the input floating dtype for the variance and offset, binary64 for integers.

    NumPy may still promote the affine output through the gains or shifts.
    A square can underflow even when the denominator is finite and positive.
    """
    z = np.asarray(z)
    if z.dtype.kind in "iu":
        z = z.astype(np.float64)
    offset = normalization_offset(epsilon, z.dtype)
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        u, denom = _row_forward(z, gains, shifts, offset)
    if not (np.isfinite(denom).all() and (denom > 0).all()):
        raise FloatingPointError("Expected a finite positive normalization denominator")
    if not np.isfinite(u).all():
        raise FloatingPointError("Nonfinite normalized output")
    return u


def row_normalize_reference(z, gains, shifts, epsilon=1e-6):
    """Binary64 comparison on stored entries, with a shifted sum and a scaled norm.

    Pass the effective native offset to isolate the effect of the reduction.
    The native forward path and the inverse replay retain their own arithmetic.
    """
    z = np.asarray(z)
    if z.ndim != 2 or not z.shape[1] or z.dtype.kind not in "iuf":
        raise ValueError("Expected a real matrix with at least one feature")
    offset = normalization_offset(epsilon, np.float64)
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        x = center_differences(z, axis=-1)
        rms = np.hypot.reduce(x, axis=-1, keepdims=True) / sqrt(z.shape[1])
        denom = np.hypot(rms, sqrt(offset))
        result = np.asarray(gains, float) * (x / denom) + np.asarray(shifts, float)
    if not (np.isfinite(denom).all() and np.isfinite(result).all()):
        raise FloatingPointError("Nonfinite reference normalization")
    return result


def recover_rows(u, gains, shifts, epsilon, *, return_diagnostics=False):
    """Estimate centered rows consistent with a saved affine output.

    Supply the effective forward offset. Recovery and replay use binary64.
    The larger of the storage and working epsilons sets screening budgets.
    At most one coordinate may be inferred per row. A rejected row raises
    ValueError. Passing does not imply joint Gram feasibility or stability.

    Pass the original storage dtype. Assume round-to-nearest with gradual
    underflow, not flush-to-zero or an earlier unrecorded loss of precision.
    Global validation errors need no row index. Failed row checks list indices.
    With return_diagnostics=True also return the inferred index (-1 for none),
    per-feature spacing budget (zero at zero gain), retained budget, radial
    margin, and centering and forward residuals.
    """
    epsilon = normalization_offset(epsilon, np.float64)
    raw = np.asarray(u)
    if raw.ndim != 2 or raw.shape[1] == 0:
        raise ValueError("Expected a matrix with at least one feature")
    work_eps = np.finfo(float).eps
    storage = np.finfo(raw.dtype) if np.issubdtype(raw.dtype, np.floating) else np.finfo(float)
    precision = max(work_eps, float(storage.eps))
    h = max(float(np.finfo(float).smallest_subnormal), float(storage.smallest_subnormal))
    d = raw.shape[1]
    u = np.asarray(raw, dtype=float)
    gains = np.broadcast_to(np.asarray(gains, dtype=float), (d,))
    shifts = np.broadcast_to(np.asarray(shifts, dtype=float), (d,))
    if not all(np.isfinite(x).all() for x in (u, gains, shifts)):
        raise ValueError("Recovery requires finite inputs, gains and shifts")
    keep = gains != 0
    if np.count_nonzero(~keep) > 1:
        raise ValueError("Recovery requires at most one zero gain")

    def reject(mask, reason):
        if mask.any():
            rows = np.flatnonzero(mask).tolist()
            raise ValueError(f"Cannot recover rows {rows}: {reason}")

    # Work in the recorded coordinates for the zero-gain test and for replay.
    tolerance = np.where(keep, 8., 4.) * precision * (1 + np.maximum(abs(u), abs(shifts)))
    with np.errstate(over="ignore", under="ignore", invalid="ignore", divide="ignore"):
        if not keep.all():
            j = np.flatnonzero(~keep)[0]
            reject(abs(u[:, j] - shifts[j]) > tolerance[:, j],
                   "output at a zero gain must equal its shift")

        y = np.zeros_like(u)
        y[:, keep] = (u[:, keep] - shifts[keep]) / gains[keep]
        # Absolute spacing matters when both ratios in the relative budget
        # vanish. Divide first: h/2 by itself can already be zero in binary64.
        spacing = np.zeros(d)
        spacing[keep] = 0.5 * (h / np.abs(gains[keep]))
        budget = np.zeros_like(u)
        budget[:, keep] = 8 * precision * (
            1 + np.abs(y[:, keep]) + np.abs(shifts[keep] / gains[keep])) + spacing[keep]
        reject(~np.isfinite(budget).all(axis=1), "nonfinite affine inverse or budget")

        cutoff = sqrt(precision)
        flagged = ~keep | (budget > cutoff)
        reject(flagged.sum(axis=1) > 1, "multiple unresolved affine coordinates")
        infer = flagged.any(axis=1)
        retained = np.where(flagged, 0., budget).sum(axis=1)
        # Only an inferred coordinate can accumulate all the retained errors.
        reject(infer & (retained > cutoff), "unresolved sum for inferred coordinate")
        y[flagged] = 0.
        residual = np.array([fsum(row) for row in y])
        reject(~infer & (abs(residual) > retained),
               "pre-affine coordinates must sum to zero")
        y[flagged] = -residual[infer]
        # With no flag, share a small residual in proportion to the budgets.
        # The total is positive here and each correction stays within budget.
        y[~infer] -= (residual[~infer] / retained[~infer])[:, None] * budget[~infer]

        margin = 1 - np.mean(y**2, axis=1)
        reject(~np.isfinite(margin) | (margin <= 0),
               "inverse radicand must be finite and positive")
        centered = sqrt(epsilon) * y / np.sqrt(margin[:, None])
        reject(~np.isfinite(centered).all(axis=1), "nonfinite inverse")
        center_error = np.array([abs(fsum(row)) for row in centered])
        reject(center_error > 8 * work_eps * (d + np.abs(centered).sum(axis=1)),
               "inverse row is not centered")
        replay, denom = _row_forward(centered, gains, shifts, epsilon)
        # An infinite denominator can erase the signal yet leave a finite
        # result within the absolute replay tolerance for a tiny gain.
        reject(~np.isfinite(denom[:, 0]), "nonfinite forward denominator")
        forward_error = np.abs(replay - u)
        reject(~np.isfinite(forward_error).all(axis=1) | (forward_error > tolerance).any(axis=1),
               "failed componentwise forward check")
    if return_diagnostics:
        return centered, {
            "inferred_index": np.where(infer, flagged.argmax(axis=1), -1),
            "spacing_budget": spacing,
            "retained_budget": retained,
            "radial_margin": margin,
            "centering_residual": center_error,
            "forward_residual": forward_error,
            "forward_tolerance": tolerance,
        }
    return centered


def example_rounded_gram():
    """A shifted coordinate is lost while the row is far from saturation."""
    case = DATA["rounded_gram"]
    q = np.array(case["query"], dtype=float)
    gram = q.T @ q
    shifts = np.array(case["shifts"])
    epsilon = case["epsilon"]
    expected = np.array(case["centered"])
    check(gram - gram.mean(axis=1, keepdims=True), expected)
    for dtype, tiny in ((np.float32, case["gains"][0]), (np.float64, case["tiny64"])):
        for gain in (tiny, -tiny, 0.):
            gains = np.array([gain, case["gains"][1]])
            saved = row_normalize(gram, gains, shifts, epsilon).astype(dtype)
            np.testing.assert_array_equal(saved, case["stored"])
            x, info = recover_rows(saved, gains, shifts, epsilon, return_diagnostics=True)
            check(x, expected)
            check(x.sum(axis=1), 0.)
            check(info["inferred_index"], [0, 0])
            check(info["radial_margin"], [1., .75])
            check(info["centering_residual"], 0.)
            np.testing.assert_array_equal(row_normalize(x, gains, shifts, epsilon).astype(dtype),
                                          saved)
            if np.any(info["forward_residual"] > info["forward_tolerance"]):
                raise AssertionError("Replay outside the componentwise budget")

        for gains in ([tiny, tiny], [tiny, 0.]):
            with np.testing.assert_raises_regex(ValueError, "multiple unresolved"):
                recover_rows(np.ones((1, 2), dtype=dtype), gains, 1., epsilon)
        with np.testing.assert_raises_regex(ValueError, r"rows \[1\].*forward"):
            recover_rows(np.array([[1., .5], [1.1, .5]], dtype=dtype), [tiny, 1.],
                         shifts, epsilon)
        # Recompute the margin after inference. The restored row (-1,1)
        # lies exactly on the boundary although its retained part is interior.
        with np.testing.assert_raises_regex(ValueError, "inverse radicand"):
            recover_rows(np.array([[1., 1.]], dtype=dtype), [tiny, 1.], shifts, epsilon)

        with np.testing.assert_raises_regex(ValueError, "nonfinite forward denominator"):
            recover_rows(np.array([[9e-10, -9e-10]], dtype=dtype), 1e-9, 0., 1e308)

        e = float(np.finfo(dtype).eps)
        cutoff = sqrt(e)
        for factor in (.99, 1.01):
            # Tune beta/gamma so that a zero normalized value straddles the cutoff.
            gain = 1 / (factor * cutoff / (8 * e) - 1)
            _, info = recover_rows(np.array([[1., 0.]], dtype=dtype), [gain, 1.], shifts,
                                   epsilon, return_diagnostics=True)
            check(info["inferred_index"], [-1 if factor < 1 else 0])
            # Each retained coordinate is reliable, but their combined
            # uncertainty may rule out restoring a third coordinate.
            gain = 1 / (factor * cutoff / (16 * e) - 1)
            args = np.ones((1, 3), dtype=dtype), [0., gain, gain], 1., epsilon
            if factor < 1:
                check(recover_rows(*args), 0.)
            else:
                with np.testing.assert_raises_regex(ValueError, "unresolved sum"):
                    recover_rows(*args)

        # No inferred coordinate. An aggregate cutoff would reject even
        # well-resolved binary32 rows of this width.
        wide = np.tile(np.array([[.5, -.5]], dtype=dtype), (1, 512))
        x, info = recover_rows(wide, 1., 0., epsilon, return_diagnostics=True)
        check(x, wide)
        check(info["inferred_index"], [-1])
    print("Rounded Gram, diagnostics, affine uncertainty and replay checks passed.")


def example_underflow():
    """Two exactly identifiable Grams can have the same affine recording."""
    case = DATA["underflow"]
    epsilon = case["epsilon"]
    for dtype in (np.float16, np.float32, np.float64):
        h = float(np.finfo(dtype).smallest_subnormal)
        for query in case["queries"]:
            a = Fraction(query["a"])
            # Compute the signal as a fraction of h. Evaluating h/2 in
            # binary64 would already round the binary64 witness to zero.
            half = a**2 / 2
            denom = Fraction(*query["denominator"])
            ratio = Fraction(*query["signal_over_h"])
            if (denom**2 != half**2 + Fraction(epsilon) or
                    half/denom != ratio or not 0 < ratio <= Fraction(1, 2)):
                raise AssertionError("Incorrect exact subnormal witness")
            q = np.array([[0., float(a)]])
            gram = q.T @ q
            if np.linalg.matrix_rank(q - q.mean(axis=1, keepdims=True)) != 1:
                raise AssertionError("The centered query must have full row rank")
            normal = row_normalize(gram, 1., 0., epsilon)
            check(normal[1], [-float(ratio), float(ratio)])
            for sign in (1., -1.):
                for gains in ([0., sign*h], [sign*h, sign*h]):
                    with np.errstate(under="ignore"):
                        saved = (normal * gains).astype(dtype)
                    np.testing.assert_array_equal(saved, np.zeros_like(saved))
                    with np.testing.assert_raises_regex(
                            ValueError, r"rows \[0, 1\].*multiple unresolved"):
                        recover_rows(saved, gains, 0., epsilon)

        # A single unresolved coordinate is recoverable in a centered pair.
        gram = np.diag([0., 1.])
        for sign in (1., -1.):
            for tiny, shift in ((h, 0.), (1e-8, [1., 0.])):
                gains = np.array([sign*tiny, 1.])
                with np.errstate(under="ignore"):
                    saved = row_normalize(gram, gains, shift, epsilon).astype(dtype)
                x, info = recover_rows(saved, gains, shift, epsilon, return_diagnostics=True)
                check(x, [[0., 0.], [-.5, .5]])
                check(info["inferred_index"], [0, 0])
                check(info["radial_margin"], [1., .75])
                if tiny == h:
                    check(info["spacing_budget"][0], .5)

        # Check the spacing cutoff without a large shift or another flag.
        e = float(np.finfo(dtype).eps)
        for factor in (.99, 1.01):
            gain = h / (2 * (factor*sqrt(e) - 8*e))
            _, info = recover_rows(np.zeros((1, 2), dtype=dtype), [gain, 1.], 0.,
                                   epsilon, return_diagnostics=True)
            check(info["inferred_index"], [-1 if factor < 1 else 0])

    tiny64 = float(np.finfo(float).smallest_subnormal)
    with np.testing.assert_raises_regex(ValueError, r"rows \[0\].*nonfinite"):
        recover_rows(np.zeros((1, 2), dtype=np.float16), [tiny64, 1.], 0., epsilon)
    print("Subnormal collisions rejected in binary16/32/64, single-flag recovery passed.")


def example_centering_order():
    """A constant Gram is independent of the reduction layout in real arithmetic."""
    q = np.full((1, 64), 10.1, dtype=np.float32)
    gram = q.T @ q
    g = np.ones(q.shape[1], dtype=q.dtype)
    shift = np.linspace(-1., 1., len(g))
    eps = normalization_offset(1e-6, gram.dtype)
    for z in (gram, gram.T):
        np.testing.assert_array_equal(z, gram[0, 0])
        # Native results are observations. Reduction strategies vary by platform.
        native = row_normalize(z, g, 0*g, eps)
        print(f"Constant Gram: strides {z.strides}, native mean {z.mean(1)[0]:.8f}, "
              f"first normalized entry {native[0, 0]:.8f}.")
        np.testing.assert_array_equal(row_normalize_reference(z, g, 0*g, eps), 0.)
        np.testing.assert_array_equal(row_normalize_reference(z, g, shift, eps),
                                      np.broadcast_to(shift, z.shape))
    # Different row offsets and a nonconstant signal check the centering axis.
    rows = np.array([[2., 4.], [6., 6.], [11., 9.]])
    check(row_normalize_reference(rows, [2., 4.], 1., 3.), [[0, 3], [1, 1], [2, -1]])
    # Row clouds are centered across rows, independently in each batch.
    raw = np.broadcast_to([.1, .3, .7], (2, 64, 3))
    np.testing.assert_array_equal(row_factor(raw), 0.)


def example_forward_order():
    """Check the actual forward path and its replay, not just final storage."""
    signs = [[0., 0.], [-1., 1.]]
    for case in DATA["forward_order"]:
        fmt = np.dtype(case["format"]).type
        p, k = case["p"], case["k"]
        q = np.array([[0., 2.**-p]], dtype=fmt)
        gains = np.full(2, 2.**-k, dtype=fmt)
        epsilon = fmt(3*2.**(-4*p-2))
        expected = np.ldexp(np.array(signs, dtype=fmt), -k-1)
        centered = np.ldexp(np.array(signs, dtype=fmt), -2*p-1)
        # A test with an absolute tolerance of 1e-11 would accept all zeros.
        saved = row_normalize(q.T @ q, gains, fmt(0), epsilon)
        np.testing.assert_array_equal(saved, expected, strict=True)
        with np.errstate(under="ignore"):
            np.testing.assert_array_equal(gains*centered, np.zeros_like(centered))
        x, info = recover_rows(saved, gains, 0., float(epsilon), return_diagnostics=True)
        np.testing.assert_array_equal(x, centered)
        np.testing.assert_array_equal(info["inferred_index"], [-1, -1])
        np.testing.assert_array_equal(info["radial_margin"], [1., .75])
        np.testing.assert_array_equal(info["forward_residual"], np.zeros_like(x))
        print(f"{fmt.__name__}: exact normalized row 2^(-{k+1}) * (-1,1) and replay passed.")


def example_forward_overflow():
    """Overflow in a square can make a large normalized signal look exactly zero."""
    for case in DATA["forward_overflow"]:
        fmt = np.dtype(case["format"]).type
        k, e = case["k"], case["e"]
        q = np.array([[0., 2.**k]], dtype=fmt)
        gram = q.T @ q
        eps, gains = fmt(2.**e), np.ones(2, dtype=fmt)
        if not (np.isfinite(gram).all() and np.isfinite(eps) and eps > 0):
            raise AssertionError("Overflow must occur during normalization")
        # Expose the collision in the unguarded kernel, then exercise the public call.
        with np.errstate(over="ignore"):
            lost, denom = _row_forward(gram, gains, fmt(0), eps)
            with np.testing.assert_raises(FloatingPointError):
                row_normalize(gram, gains, fmt(0), eps)
        if not np.isposinf(denom[1, 0]):
            raise AssertionError("Expected the second denominator to overflow")
        np.testing.assert_array_equal(lost, np.zeros_like(gram), strict=True)
        x, info = recover_rows(lost, gains, 0., float(eps), return_diagnostics=True)
        np.testing.assert_array_equal(x, np.zeros_like(x))
        np.testing.assert_array_equal(info["radial_margin"], [1., 1.])
        np.testing.assert_array_equal(info["forward_residual"], np.zeros_like(x))
        magnitude = 1 / sqrt(1 + 2.**(e - 4*k + 2))
        check(magnitude, 1 / sqrt(1 + 2.**-38) if fmt == np.float16 else 4 / sqrt(17))
        print(f"{fmt.__name__}: overflow rejected, exact magnitude {magnitude:.13f}.")

    # A nonfinite shift can propagate without an arithmetic flag.
    with np.testing.assert_raises(FloatingPointError):
        row_normalize(np.zeros((1, 2)), 1., np.nan, 1.)


def example_forward_offset():
    """The denominator alone cannot validate the offset on a nonconstant row."""
    for z in (np.zeros((1, 2)), 2*np.eye(2)):
        for eps in (0., -.25, -1., np.inf, -np.inf, np.nan, [1.], 1j, True, np.bool_(True)):
            for fn in (row_normalize, row_normalize_reference, recover_rows):
                with np.testing.assert_raises_regex(ValueError, "offset|epsilon"):
                    fn(z, 1., 0., eps)
    check(row_normalize(2*np.eye(2), 1., 0., 3.), np.eye(2) - .5)
    for case in DATA["offset_underflow"]:
        fmt = np.dtype(case["format"]).type
        scale = 2.**case["gram_exponent"]
        eps = 2.**case["offset_exponent"]
        gram = np.eye(2, dtype=fmt) * fmt(scale)
        # The variance survives exactly. Only the offset rounds to zero.
        x = scale/2
        np.testing.assert_equal(float(fmt(x)*fmt(x)), x*x)
        floor = np.finfo(fmt).smallest_subnormal
        np.testing.assert_equal(eps, float(floor)/2)
        for offset in (eps, np.float64(eps), np.array(eps), float(np.finfo(fmt).max)*2):
            with np.testing.assert_raises_regex(ValueError, "finite positive epsilon"):
                row_normalize(gram, 1., 0., offset)
        # Widening the Gram explicitly lets both scalar types retain the offset.
        for offset in (eps, np.float64(eps)):
            out = row_normalize(gram.astype(float), 1., 0., offset)
            check(out[0, 0], x/sqrt(x*x + eps))
        # A rounded positive subnormal must actually be used in the variance sum.
        rounded = np.float64(1.25*float(floor))
        u = row_normalize(gram, 1., 0., rounded)
        np.testing.assert_equal(u.dtype, np.dtype(fmt))
        np.testing.assert_equal(normalization_offset(rounded, fmt), floor)
        np.testing.assert_array_equal(u, row_normalize(gram, 1., 0., floor))
        print(f"{fmt.__name__}: vanished offsets rejected, positive subnormal retained.")


def example_square_underflow():
    """A saved row can replay exactly after the forward variance rounded to zero."""
    for case in DATA["square_underflow"]:
        fmt = np.dtype(case["format"]).type
        p = case["p"]
        eps = np.finfo(fmt).smallest_subnormal
        q = np.array([[0., 2.**(-p)]], dtype=fmt)
        gram = q.T @ q
        x = 2.**(-2*p-1)
        with np.errstate(under="ignore"):
            centered = gram - gram.mean(axis=1, keepdims=True)
            np.testing.assert_array_equal(centered[1], [-x, x])
            np.testing.assert_array_equal(centered**2, np.zeros_like(gram))
            saved = row_normalize(gram, fmt(1), fmt(0), eps)
        # Scaling before squaring gives a reference even at the binary64 floor.
        scaled = x/sqrt(float(eps))
        reference = scaled/sqrt(1 + scaled**2)
        if saved.dtype != fmt or not saved[1, 1] > reference:
            raise AssertionError("Expected a larger magnitude after square underflow")
        np.testing.assert_allclose(reference, 1/sqrt(case["squared_denominator"]), atol=0.)
        np.testing.assert_array_equal(saved[1], np.array([-case["saved"], case["saved"]], dtype=fmt))
        if case["relative_error"] is None:
            with np.testing.assert_raises_regex(ValueError, "forward check"):
                recover_rows(saved, 1., 0., float(eps))
            print("float64: replay rejected the square-underflow example.")
            continue
        recovered, info = recover_rows(saved, 1., 0., float(eps), return_diagnostics=True)
        # For this query D_22 = 2 x, so this is also the Gram ratio.
        ratio = recovered[1, 1]/x
        np.testing.assert_allclose(ratio-1, case["relative_error"], rtol=1e-7, atol=0.)
        # A rescaled query realizes the inferred rows even though the Gram changed.
        candidate = np.array([[0., sqrt(2*recovered[1, 1])]])
        inferred = candidate.T @ candidate
        np.testing.assert_allclose(inferred - inferred.mean(axis=1, keepdims=True),
                                   recovered, rtol=1e-14, atol=0.)
        np.testing.assert_array_equal(info["forward_residual"], np.zeros_like(gram))
        np.testing.assert_allclose(info["radial_margin"][1], 1-scaled**2, atol=1e-7)
        print(f"{fmt.__name__}: zero replay residual, relative Gram error {ratio-1:.6%}.")


def example_joint_feasibility():
    """The centered range test is independent of the row and PSD checks."""
    # B has zero row sums, CB is zero, yet B does not annihilate ker(CB).
    v = np.array([1., -1.])
    b = np.outer(np.ones(2), v)
    c = np.eye(2) - .5
    check(b.sum(axis=1), 0.)
    check(c @ b, 0.)
    check(b @ v, [2., 2.])
    check(recover_rows(row_normalize(b, 1., 0., 1.), 1., 0., 1.), b)

    case = DATA["rank_decision"]
    q = np.array([case["numerators"]], dtype=float) / case["denominator"]
    gram = q.T @ q
    gains, eps = case["gains"], case["epsilon"]
    u = row_normalize(gram, gains, 0., eps)
    b, info = recover_rows(u, gains, 0., eps, return_diagnostics=True)
    d = q.shape[1]
    k = (np.eye(d) - 1/d) @ b
    left, values, right = np.linalg.svd(k)
    best = b @ np.outer(right[0], left[:, 0]) @ b.T / values[0]
    check(best, gram)
    if min(info["radial_margin"]) <= .96:
        raise AssertionError("Expected a well-resolved radial margin")
    # The small singular values depend on the numerical library. Report
    # the cutoff result without requiring a particular spurious rank.
    automatic = b @ np.linalg.pinv(k, rcond=case["relative_cutoff"]) @ b.T
    errors = [np.linalg.norm(x-gram)/np.linalg.norm(gram) for x in (automatic, best)]
    print(f"Gram cutoff example: singular values {values}, "
          f"relative errors {errors[0]:.4g} (cutoff), {errors[1]:.4g} (rank one).")


def example_row_image():
    """Check unattainable outputs, and both sides of each precision budget."""
    with np.testing.assert_raises_regex(ValueError, r"rows \[1\].*sum to zero"):
        recover_rows([[.25, -.25], [.25, .25]], [1., 1.], 0., 1.)
    with np.testing.assert_raises_regex(ValueError, r"rows \[1\].*equal its shift"):
        recover_rows([[.25, 0.], [.25, 9.]], [1., 0.], 0., 1.)

    for dtype in (np.float32, np.float64):
        u = float(np.finfo(dtype).eps)
        # For d=2, zero shifts and a near-zero row, the sum budget is about 16u.
        recover_rows(np.array([[0., 15*u]], dtype=dtype), 1., 0., 1.)
        with np.testing.assert_raises_regex(ValueError, "sum to zero"):
            recover_rows(np.array([[0., 17*u]], dtype=dtype), 1., 0., 1.)
        # At beta=1, the zero-gain budget is about 8u.
        recovered = recover_rows(np.array([[1+7*u, .5]], dtype=dtype), [0., 1.], 1., 1.)
        check(recovered, np.array([[.5, -.5]]) / sqrt(.75))
        with np.testing.assert_raises_regex(ValueError, "equal its shift"):
            recover_rows(np.array([[1+9*u, .5]], dtype=dtype), [0., 1.], 1., 1.)
        # A genuine forward pass rounded to the storage format with a small gain.
        gains = np.array([.001, -1.])
        original = np.array([[.3, -.3]])
        recorded = row_normalize(original, gains, 2., 1.).astype(dtype)
        result = recover_rows(recorded, gains, 2., 1.)
        np.testing.assert_allclose(result, original, atol=4000*u, rtol=0)
    print("Row image and binary32/binary64 tolerance boundaries passed.")


def example_gain_boundary(rng):
    # Use a moderate offset to avoid amplification of rounding in the inverse.
    epsilon = 0.25
    for d in (2, 3, 6):
        q = rng.normal(size=(3, d))
        q[:, -1] = q[:, 0]
        gram = q.T @ q
        shifts = rng.normal(size=d)
        for missing in (None, *range(d)):
            gains = (-1.0)**np.arange(d) * np.linspace(0.5, 1.5, d)
            if missing is not None:
                gains[missing] = 0
            u = row_normalize(gram, gains, shifts, epsilon)
            check(recover_rows(u, gains, shifts, epsilon),
                  gram - gram.mean(axis=1, keepdims=True))
            check(row_normalize(gram + 1.0, gains, shifts, epsilon), u)
        for i, j in zip(*np.triu_indices(d, 1)):
            gains = np.ones(d)
            gains[[i, j]] = 0
            v = np.eye(d)[i] - np.eye(d)[j]
            check(row_normalize(np.outer(v, v), gains, shifts, epsilon),
                  row_normalize(np.zeros((d, d)), gains, shifts, epsilon))
            check(feature_data(v[None, :])[0][i, j], 4)
    case = DATA["precision"]
    a, b = [row_normalize(m * np.eye(2), 1., 0., case["epsilon"])
            for m in case["gram_multipliers"]]
    gap = np.linalg.norm(a - b)
    np.testing.assert_allclose(gap, case["frobenius_gap"], rtol=1e-5, atol=0)
    np.testing.assert_array_equal(a.astype(np.float32), b.astype(np.float32))
    for rounded in (a.astype(np.float32), b.astype(np.float32)):
        with np.testing.assert_raises_regex(ValueError, "inverse radicand"):
            recover_rows(rounded, np.ones(2), 0., case["epsilon"])
    for eps in (0., -1., np.inf, np.nan):
        with np.testing.assert_raises_regex(ValueError, "positive epsilon"):
            recover_rows(a, np.ones(2), 0., eps)
    for bad in (np.inf, np.nan):
        for args in ((a * bad, 1., 0.), (a, [bad, 1.], 0.), (a, 1., bad)):
            with np.testing.assert_raises_regex(ValueError, "finite inputs"):
                recover_rows(*args, 1.)
    with np.testing.assert_raises_regex(ValueError, "one zero gain"):
        recover_rows(a, [0., 0.], 0., 1.)
    for bad in (1., 1.5, 1e200):
        with np.testing.assert_raises_regex(ValueError, r"rows \[1\]"):
            recover_rows([[0., 0.], [bad, 0.]], [1., 0.], 0., 1.)
    print(f"Gain boundary passed. Gap {gap:.3g}, both binary32 inverses rejected.")


def check_completions(q, rank):
    """Recover the minimum Gram from normalized data, then vary the offset."""
    s, d = q.shape
    c = np.eye(d) - np.ones((d, d)) / d
    x = q @ c
    exact = q.T @ q
    # Recover B through the row inverse, including one missing coordinate.
    gains = np.arange(d, dtype=float)
    u = row_normalize(exact, gains, .25, 1.)
    b = recover_rows(u, gains, .25, 1.)
    k = c @ b
    check(k, x.T @ x)
    # In this synthetic test the centered rank is prescribed by construction.
    left, _, _ = np.linalg.svd(x, full_matrices=True)
    check(np.linalg.matrix_rank(x, tol=1e-10), rank)
    minimum = b @ np.linalg.pinv(k, rcond=1e-11) @ b.T
    p = left[:, :rank] @ left[:, :rank].T
    mu = q.mean(axis=1)
    check(minimum, q.T @ p @ q)
    check(exact, minimum + np.linalg.norm(mu - p @ mu)**2)
    if rank == s:
        check(minimum, exact)
    else:
        for offset in (0., .75, 3.):
            factor = x + (p @ mu + sqrt(offset) * left[:, rank])[:, None]
            gram = factor.T @ factor
            check(gram, minimum + offset)
            check(row_normalize(gram, gains, .25, 1.), u)


def example_inverse_limits():
    """Near rank loss the normalized gap vanishes far from radial saturation."""
    case = DATA["near_rank_loss"]
    t = case["t"]
    q = np.array([[[a+t, a-t]] for a in case["centers"]])
    gram = q.transpose(0, 2, 1) @ q
    u = np.array([row_normalize(g, 1., 0., case["epsilon"]) for g in gram])
    check(np.linalg.svd(q - q.mean(axis=2, keepdims=True), compute_uv=False), sqrt(2)*t)
    check(gram[1] - gram[0], [[3+2*t, 3.], [3., 3-2*t]])
    check(np.linalg.norm(gram[1] - gram[0]), case["gram_gap"])
    np.testing.assert_allclose(np.linalg.norm(u[1] - u[0]), case["normalized_gap"],
                               rtol=1e-8, atol=0.)
    if np.min(1 - np.mean(u**2, axis=2)) < .99:
        raise AssertionError("Example too close to radial saturation")

    # Right-centered data have zero second difference along a translation.
    x = np.array([[1, 0, -1], [0, 1, -1]])
    v = np.array([[2], [-1]])
    factors = [x + a*v for a in (-1, 0, 1)]
    grams = [f.T @ f for f in factors]
    delta2 = grams[2] + grams[0] - 2*grams[1]
    check(delta2, 2*np.sum(v**2))
    check(delta2 @ (3*np.eye(3) - 1), 0.)
    for f in factors:
        check_completions(f, 2)
    print("Rank loss and nonlinear Gram recovery passed.")


def least_centered_gain(gains):
    """Least singular value of the diagonal gain map on the zero-sum hyperplane."""
    g = np.asarray(gains, dtype=float)
    if g.ndim != 1 or g.size < 2 or not np.isfinite(g).all():
        raise ValueError("Expected at least two finite gains")
    j = np.argmin(np.abs(g))
    keep = np.arange(g.size) != j
    rest = g[keep]
    second = np.min(np.abs(rest))
    if second == 0:
        return 0.
    # W parametrizes zero-sum vectors. Apply (I + r r^T)^(-1/2) on the
    # right so only a largest singular value is needed. All ratios are bounded.
    with np.errstate(over="raise", invalid="raise", divide="raise", under="ignore"):
        r = g[j] / rest
        a = sqrt(1 + r @ r)
        w = np.eye(g.size)[:, keep]
        w[j] = -1
        w *= second / rest
        scaled = w - np.outer(w @ r, r) / (a * (a + 1))
        try:
            stretch = 1 / np.linalg.svd(scaled, compute_uv=False)[0]
        except np.linalg.LinAlgError as exc:
            raise FloatingPointError("Unresolved centered gain decomposition") from exc
        low = 1 / sqrt(g.size)
        high = sqrt((1 + (g[j] / second)**2) / 2)
        if not low*(1-1e-12) <= stretch <= high*(1+1e-12):
            raise FloatingPointError("Centered gain outside its analytic bracket")
        estimate = second * stretch
        if estimate < np.finfo(float).tiny:
            raise FloatingPointError("Centered gain unresolved at subnormal precision")
        return float(estimate)


def example_gain_stretch():
    for d in (2, 3, 7, 64):
        check(least_centered_gain(np.ones(d)), 1.)
        gamma = np.ones(d)
        gamma[0] = 0.
        v = np.ones(d)
        v[0] = 1-d
        check(least_centered_gain(gamma), 1/sqrt(d))
        check(np.linalg.norm(v*gamma)/np.linalg.norm(v), 1/sqrt(d))
        gamma[-1] = 0.
        check(least_centered_gain(gamma), 0.)
    # Independent two-dimensional Rayleigh quotient on (-x-62y,x,y,...,y).
    # Evaluate the smaller root without subtraction of nearly equal numbers.
    t = DATA["gain_test"]["small_gain"]
    with localcontext() as ctx:
        ctx.prec = 100
        u = Decimal.from_float(t)
        b = 2 + 63*u*u
        expected = float(u*(2/(b+(b*b-256*u*u).sqrt())).sqrt())
    estimates = []
    for i, j in permutations(range(64), 2):
        g = np.ones(64)
        g[i], g[j] = 0., t
        estimates.append(least_centered_gain(g))
    np.testing.assert_allclose(estimates, expected, rtol=1e-12, atol=0.)
    for g in ([1., -1., 1.], [-t, t, 1., -2.], [t, -2*t, -.75, 1.]):
        np.testing.assert_allclose(least_centered_gain(g), least_centered_gain(np.abs(g)[::-1]),
                                   rtol=1e-12, atol=0.)
    with np.testing.assert_raises(FloatingPointError):
        least_centered_gain([0., np.finfo(float).smallest_subnormal, 1.])
    print(f"Centered gain: {len(estimates)} placements at {expected:.9g}, signs and ties passed.")


def example_stability():
    """Check the two-point bound without assuming identical query row spaces."""
    rng = np.random.default_rng(DATA["seed"])
    for s, d in ((1, 2), (2, 3), (2, 6), (5, 8)):
        e = np.ones(d) / sqrt(d)
        c = np.eye(d) - np.outer(e, e)
        for _ in range(25):
            q, qp = rng.normal(size=(2, s, d))
            if any(np.linalg.matrix_rank(a @ c) != s for a in (q, qp)):
                raise AssertionError("The bound needs identifiable Grams")
            # Embed the last d-1 coordinates back into the centered subspace.
            z, zp = (np.linalg.pinv(a @ c) @ (a @ e) for a in (q, qp))
            delta = qp.T @ qp - q.T @ q
            db = delta @ c
            check(e @ delta @ e, (z + zp) @ (db.T @ e) - z @ (c @ db) @ zp)
            tau = max(np.linalg.norm(z), np.linalg.norm(zp))
            bound = sqrt(2 + 4*tau**2 + tau**4) * np.linalg.norm(db)
            if np.linalg.norm(delta) > bound * (1 + 1e-11):
                raise AssertionError("Two-point completion bound failed")

            # Apply the complete estimate to feasible endpoints only.
            grams = np.array([a.T @ a for a in (q, qp)])
            eps = .75
            radial = np.array([row_normalize(m, 1., 0., eps) for m in grams])
            margin = np.min(1 - np.mean(radial**2, axis=-1))
            for smallest in (0., 1e-12, .5):
                gains = np.linspace(.5, 1.5, d)
                gains[0] = -smallest
                shifts = np.linspace(-1., .75, d)
                u, up = gains * radial + shifts
                g2 = np.sort(abs(gains))[1]
                kappa = least_centered_gain(gains)
                if kappa < g2/sqrt(d)*(1-1e-12):
                    raise AssertionError("Gain stretch below the second-gain bound")
                affine_bound = np.linalg.norm(up - u) / kappa
                row_bound = sqrt(eps) * affine_bound / margin**1.5
                gram_bound = sqrt(2 + 4*tau**2 + tau**4) * row_bound
                for gap, limit in ((radial[1] - radial[0], affine_bound),
                                   (db, row_bound), (delta, gram_bound)):
                    if not np.isfinite(limit) or np.linalg.norm(gap) > limit * (1 + 1e-11):
                        raise AssertionError("Feasible-pair recovery bound failed")

    # Dyadic steps keep the differences in the unnormalized Grams resolvable.
    for k in (8, 12, 16):
        t = 2.**(-k)
        q = np.array([[[1+t, 1-t]], [[2+t/2, 2-t/2]]])
        d1, d2 = q.transpose(0, 2, 1) @ q
        delta = d2 - d1
        b_gap = np.linalg.norm(delta - delta.mean(axis=1, keepdims=True))
        check(np.linalg.norm(delta)**2, 36 + 2.25*t**4)
        np.testing.assert_allclose(b_gap, 1.5*t*t, atol=0, rtol=1e-12)
        u_gap = np.linalg.norm(row_normalize(d2, 1., 0., 1.) - row_normalize(d1, 1., 0., 1.))
        np.testing.assert_allclose(u_gap / b_gap, 1., atol=0, rtol=2*t*t)
        np.testing.assert_allclose(t*t * np.linalg.norm(delta) / u_gap, 4.,
                                   atol=0, rtol=2*t*t)
    print("Two-point identity, completion bound and inverse-square example passed.")


def example_fixed_length(rng):
    """Exercise the completion formula, rank obstructions and same-shape ambiguity."""
    check_completions(np.zeros((2, 3)), 0)
    for s, d in [(1, 2), (2, 4), (4, 4), (7, 4)]:
        center = np.eye(d) - np.ones((d, d)) / d
        q = rng.normal(size=(s, d))
        check_completions(q, min(s, d-1))
        if s < d:
            if np.linalg.matrix_rank(q @ center) != s:
                raise AssertionError("Expected full centered row rank")
            gram = q.T @ q
            # A negative shift violates positivity on the projected ones vector.
            v = np.ones(d) - np.linalg.pinv(q) @ (q @ np.ones(d))
            check(q @ v, 0.)
            if v @ (gram - 1.) @ v >= 0 or np.linalg.matrix_rank(gram + 1.) != s + 1:
                raise AssertionError("Fixed-length Gram obstruction failed")
        # Include a rank-deficient Q and one with the constant direction in its row space.
        for a in (0., -1., 2.):
            w = rng.normal(size=s)
            w /= np.linalg.norm(w)
            x = q - np.outer(w, w @ q) + a * w[:, None]
            check(w @ x, a)
            if np.linalg.matrix_rank(x @ center, tol=1e-10) >= s:
                raise AssertionError("Expected deficient centered row rank")
            offset = 0.75
            xp = x + (sqrt(a*a + offset) - a) * w[:, None]
            g, gp = x.T @ x, xp.T @ xp
            check(gp, g + offset)
            for gains in (np.ones(d), np.arange(d)):
                check(row_normalize(g, gains, 0., 0.25), row_normalize(gp, gains, 0., 0.25))
    print("Fixed-length uniqueness obstructions and same-shape witnesses passed.")


def check_transfer(gram, delta, gains, shifts, epsilon):
    d = len(gram)
    c = np.eye(d) - np.ones((d, d)) / d
    x = gram @ c
    a = np.sqrt(np.mean(x**2, axis=1) + epsilon)
    y = x / a[:, None]
    i, j = np.triu_indices(d, 1)
    products = a[i] * a[j]
    dx2 = np.sum((x[i] - x[j])**2, axis=1)
    dy2 = np.sum((y[i] - y[j])**2, axis=1)
    check(dx2 - products * dy2, d * (a[i] - a[j])**2 * (1 + epsilon / products))
    u = row_normalize(gram, gains, shifts, epsilon)
    g2 = np.max(np.abs(gains))**2
    # The shared row map tanh has L = 1.
    chain = np.array([np.linalg.norm(c @ np.tanh(u))**2,
                      np.linalg.norm(c @ u)**2,
                      g2 * np.sum(dx2 / products) / d,
                      g2 * np.linalg.norm(c @ delta @ c)**2 / (4 * epsilon)])
    if not np.all(chain[:-1] <= chain[1:] + 1e-10):
        raise AssertionError(f"Row energy bounds failed: {chain}")


def example_metric_input(rng):
    """Check the Gram, the two centerings and the invariant input family."""
    for s, d in [(1, 2), (4, 7), (8, 4)]:
        q = rng.normal(size=(s, d))
        delta, r = feature_data(q)
        gram = q.T @ q
        c = np.eye(d) - np.ones((d, d)) / d
        check(gram, (r[:, None] + r[None, :] - delta) / 2)
        check(c @ gram @ c, -c @ delta @ c / 2)
        check(gram @ c, ((c @ r)[None, :] - delta @ c) / 2)
        spectrum = np.linalg.svd(q @ c, compute_uv=False)
        check(np.linalg.norm(c @ gram @ c)**2, np.sum(spectrum**4))

        # A common squared shift at the anchor leaves the residual input fixed.
        more = np.vstack([q, np.full((1, d), sqrt(0.7))])
        delta2, r2 = feature_data(more)
        check(delta2, delta)
        check(c @ r2, c @ r)
        gains = np.linspace(0.5, 1.5, d)
        shifts = rng.normal(size=d)
        epsilon = 1e-6
        normalized = row_normalize(gram, gains, shifts, epsilon)
        check(row_normalize(more.T @ more, gains, shifts, epsilon), normalized)

        t = rng.normal(size=s)
        moved_delta, moved_r = feature_data(q + t[:, None])
        check(moved_delta, delta)
        check(c @ (moved_r - r), 2 * c @ q.T @ t)
        check_transfer(gram, delta, gains, shifts, epsilon)
        check_transfer(np.zeros_like(gram), np.zeros_like(delta), gains, shifts, epsilon)
        check_transfer(np.ones_like(gram), np.zeros_like(delta), -gains, shifts, 0.25)

    case = DATA["translation"]
    q = np.array(case["query"], dtype=float)
    translated = q + np.array(case["offset"])[:, None]
    eps = case["epsilon"]
    check(feature_data(q)[0], feature_data(translated)[0])
    check(row_normalize(q.T @ q, 1., 0., eps)[0], [0., 0.])
    check(row_normalize(translated.T @ translated, 1., 0., eps)[0],
          np.array([-1., 1.]) / sqrt(1 + 4 * eps))
    for raw, limit in [(q, 1.), (translated, 0.)]:
        y = row_normalize(raw.T @ raw, 1., 0., 1e-13)
        check(np.linalg.norm(y - y.mean(0))**2, limit)
    gram = translated.T @ translated
    x = gram - gram.mean(axis=1, keepdims=True)
    a = np.sqrt(np.mean(x**2, axis=1) + 1e-13)
    check(np.sum((x[0] - x[1])**2) / (2 * a.prod()), .5)
    print("Anchored Gram, translation, finite differences and row energies passed.")


def rank_mod_prime(array, prime):
    """Gaussian elimination over the small prime field used by the slice check."""
    a = np.asarray(array, dtype=np.int64) % prime
    rank = 0
    for j in range(a.shape[1]):
        candidates = np.flatnonzero(a[rank:, j])
        if not candidates.size:
            continue
        pivot = rank + candidates[0]
        a[[rank, pivot]] = a[[pivot, rank]]
        a[rank] = a[rank] * pow(int(a[rank, j]), -1, prime) % prime
        a[rank+1:] = (a[rank+1:] - a[rank+1:, j, None] * a[rank]) % prime
        rank += 1
    return rank


def symmetric_slices(d, centered):
    """Integer basis in coordinates adapted to the constant direction."""
    e = np.eye(d, dtype=np.int64)
    basis = [np.outer(v, v) for v in e[int(centered):]]
    for i in range(d):
        for j in range(i):
            m = np.outer(e[i], e[j])
            basis.append(m + m.T)
    return np.array(basis)


def example_common_rows():
    """The row maps are identical across all contexts and feature coordinates."""
    case = DATA["common_rows"]
    rng = np.random.default_rng(case["seed"])
    for m, d in ((1, 1), (1, 4), (4, 2), (7, 4), (2, 11)):
        a = rng.integers(-5, 6, (m, d, d)).astype(float)
        v = rng.standard_normal((m, d))
        u = rng.standard_normal(d)
        # Act on just the middle index. Compare with a direct centering calculation.
        project = np.ones((d, d))/d
        means = a.mean(axis=1)
        repeated = project @ a
        check(repeated, np.broadcast_to(means[:, None, :], a.shape))
        check(project @ repeated, repeated)
        within = np.sum(center_differences(a)**2)
        check(np.sum((a-v[:, None, :])**2), within + d*np.sum((means-v)**2))
        check(np.sum((a-repeated)**2), within)
        grand = means.mean(axis=0)
        between = np.sum((means-grand)**2)
        check(np.sum((a-u)**2), within + d*between + m*d*np.sum((grand-u)**2))
        check(np.sum((a-grand)**2), within + d*between)
        # Select one fixed index for the whole family, then sum over contexts.
        losses = np.array([np.sum((a-a[:, i:i+1, :])**2) for i in range(d)])
        check(losses.mean(), 2*within)
        if losses.min() > 2*within + 1e-10:
            raise AssertionError("No common row index attained the average bound")
        # Average over the row index before choosing a single weighted minimizer.
        by_context = np.array([np.sum((a-a[:, i:i+1, :])**2, axis=(1, 2)) for i in range(d)])
        for w in (np.arange(m), np.arange(1, m+1)[::-1], np.zeros(m)):
            weighted = by_context @ w
            bound = 2 * (np.sum((a-repeated)**2, axis=(1, 2)) @ w)
            check(weighted.mean(), bound)
            if weighted.min() > bound + 1e-10:
                raise AssertionError("Weighted selector exceeds the pair average")
        # Query and row map are synthetic. All features enter the chosen Gram row.
        q = rng.standard_normal((m, 5, d))

        def phi(rows):
            return np.tanh(row_normalize(rows.reshape(-1, d), 1., 0., .75)).reshape(rows.shape)

        full = phi(q.swapaxes(1, 2) @ q)
        for i in range(d):
            one = phi(q[:, :, i:i+1].swapaxes(1, 2) @ q)
            check(one, full[:, i:i+1, :])
        sharp = np.eye(d)
        check([np.sum((sharp-sharp[i])**2) for i in range(d)], [2*(d-1)]*d)
        check(np.sum(center_differences(sharp)**2), d-1)

    # A single fixed row map cannot recover these two rank-one slices
    # from one coordinate. Their row-index flattening contains an identity.
    slices = np.eye(2, dtype=int)[:, :, None] * np.array([1, -1])
    check([rank_mod_prime(x, 101) for x in slices], [1, 1])
    check(rank_mod_prime(slices.transpose(1, 0, 2).reshape(2, -1), 101), 2)
    # Both slices collapse. Proportional context means still need distinct rows.
    means = np.array([[1, 2], [2, 4]])
    check(rank_mod_prime(means, 101), 1)
    check(np.sum(center_differences(means)**2), 2.5)
    for d in case["widths"]:
        eye = np.eye(d)
        rows = eye - 1/d
        eps = case["offset"]
        gain = sqrt((d-1)/(d*d) + eps)
        check(row_normalize(rows, gain, 1/d, eps), eye)
        # Each context k repeats the k-th coordinate vector d times.
        a = np.broadcast_to(eye[:, None, :], (d, d, d))
        check(a.mean(axis=1), eye)
        check(a[:, 0, :], eye)
        check(a[:, -1, :], eye)
        check(np.sum(center_differences(a)**2), 0.)
        check(np.sum((a-1/d)**2), d*(d-1))
        check(rank_mod_prime(a.reshape(d, -1), 101), d)
        check(rank_mod_prime(d*eye - 1, 101), d-1)
    # Group the copies by site. The context flattening gives a certified
    # lower bound, and repeating the matrix decomposition gives the upper.
    base = np.broadcast_to(np.eye(3, dtype=int)[:, None, :], (3, 3, 3))
    power = np.ones((1, 1, 1), dtype=int)
    for n, target in enumerate(case["power_ranks"], 1):
        power = np.kron(power, base)
        check(rank_mod_prime(power.reshape(3**n, -1), 101), target)
        check(power, np.broadcast_to(np.eye(3**n)[:, None, :], power.shape))
        check(target, 3**n)
    print("Common row restriction: projection, shared selection, fixed-row loss and ranks 3, 9, 27 passed.")


def example_one_sided_spanning():
    """Compute exact ranks modulo 101. A maximal minor lifts to the reals.

    The common invertible second map commutes with changes on the first
    input. Omitting it leaves the real span dimension unchanged.
    """
    data = DATA["one_sided_spanning"]
    prime = data["prime"]
    for d in (3, 4, 5):
        # The two-translate proof uses original coordinates. To impose
        # 1^T M 1 = 0, eliminate the first diagonal unit using the entry sum.
        full = symmetric_slices(d, False)
        for basis in (full, full[1:] - full[1:].sum(axis=(1, 2))[:, None, None]*full[0]):
            moved = np.diag(np.arange(1, d+1)) @ basis
            check(rank_mod_prime(np.vstack((basis, moved)).reshape(-1, d*d), prime), d*d)

    for spec in data["powers"]:
        d, n = spec["width"], spec["copies"]
        word = d**n
        for centered, key in enumerate(("I", "C")):
            basis = symmetric_slices(d, centered)
            slices = basis
            for _ in range(n-1):
                # Kronecker products with both inputs grouped into feature words.
                slices = np.kron(slices[:, None], basis[None, :]).reshape(
                    -1, slices.shape[1]*d, slices.shape[2]*d)
            r = d*(d+1)//2 - centered
            check(slices.shape, [r**n, word, word])
            count = (word**2 + r**n - 1) // r**n
            check(count, spec["minimum"][centered])
            stack = []
            if spec[key] == "explicit":
                ranks = []
                for signed in data[key]["signed_rows"]:
                    g = np.asarray(signed)
                    np.testing.assert_array_equal(np.sort(abs(g)), np.arange(1, word+1))
                    moved = slices[:, abs(g)-1, :] * np.sign(g)[None, :, None]
                    stack.append(moved.reshape(len(slices), -1))
                    ranks.append(rank_mod_prime(np.vstack(stack), prime))
                np.testing.assert_array_equal(ranks, data[key]["ranks"])
                print(f"First-input translates {key}: ranks {ranks} modulo {prime}.")
                rank = ranks[-1]
            else:
                rng = np.random.default_rng(data["seed"])
                stack.append(slices.reshape(len(slices), -1))
                for _ in range(count-1):
                    if spec[key] == "signed":
                        perm = rng.permutation(np.arange(word))
                        signs = rng.choice([-1, 1], word)
                        moved = slices[:, perm, :] * signs[None, :, None]
                    elif spec[key] == "dense":
                        moved = rng.integers(0, prime, size=(word, word)) @ slices
                    else:
                        raise ValueError("Unknown first-input map")
                    stack.append(moved.reshape(len(slices), -1))
                rank = rank_mod_prime(np.vstack(stack), prime)
            if len(stack) != count or rank != word**2:
                raise AssertionError("First-input maps did not attain the output cut")
            print(f"d={d}, N={n}, {key}: rank {rank} modulo {prime}, minimum {count}.")


def wire_bounds(d, rank, copies):
    """Output cut and real dimension ceiling, both evaluated by integer division."""
    n, r = d**copies, rank**copies
    return 1 + (n*n - 1)//r, 1 + (n*(2*n - 1) - 1)//r


def pivot_upper(d, copies, centered):
    """Ceiling for arbitrary first-input maps, conditional on the spread test."""
    r = d*(d+1)//2 - int(centered)
    if centered and 2*((d*(d+1))**copies - (d*(d-1))**copies) > (2*r)**copies:
        return None
    return ceil(Fraction((2*d+2)*d**(2*copies), (2*d+1)*r**copies))


def example_finite_wires():
    """Compare independent sufficient bounds with the all-width minimum."""
    spec = DATA["polarization"]
    d, expected = spec["d"], spec["finite_bounds"]
    for key in ("I", "C"):
        rank = spec[key]["rank"]
        large = [ceil(Fraction(d*d, rank)**n) for n in (10, 11, 12)]
        if large != spec[key]["minima_10_to_12"]:
            raise AssertionError(f"Incorrect exact wire minima for {key}")
        print(f"d={d}, {key}: minima {large} at ten through twelve copies.")
        cuts, repeated, minima = [], [], []
        for copies in range(1, 7):
            cut, general = wire_bounds(d, rank, copies)
            product = 2**copies
            pivot = pivot_upper(d, copies, key == "C")
            if pivot is None or pivot != cut:
                raise AssertionError("Width-64 pivot bound should match the cut through six copies")
            upper = min(product, general, pivot)
            if cut > upper:
                raise AssertionError("Cut exceeds a valid construction")
            cuts.append(cut)
            repeated.append(product)
            minima.append(cut if upper == cut else None)
            if copies == 2:
                n = d**copies
                signed = ceil(n*n / rank**copies * (1 + 2*log(n)))
                actual = dict(cut=cut, general=general, signed_bound=signed,
                              repeated=product, minimum=minima[-1])
                if actual != spec["two_copies"]:
                    raise AssertionError(f"Two-copy estimates disagree for {key}: {actual}")
        if dict(cuts=cuts, repeated=repeated, minima=minima) != expected:
            raise AssertionError(f"Finite bounds disagree for {key}")
        print(f"d={d}, {key}: minima {minima} at one through six copies.")
    if pivot_upper(3, 2, True) is not None or pivot_upper(64, 7, False) != 116:
        raise AssertionError("Respect the spread condition and a gap between ceilings")

    # The real dimension bound can improve on repeating an optimal block.
    case = DATA["real_bound_comparison"]
    d, copies, block = case["width"], case["copies"], case["block"]
    cut, general = wire_bounds(d, d*(d+1)//2, copies)
    block_min = next(row["minimum"][0] for row in DATA["one_sided_spanning"]["powers"]
                     if (row["width"], row["copies"]) == (d, block))
    repeated_block = block_min**(copies//block)
    if (copies % block or not cut <= general < repeated_block or
            (cut, general, repeated_block) != (case["cut"], case["general"], case["repeated_block"])):
        raise AssertionError("Incorrect comparison with repeated identity blocks")
    improved = pivot_upper(d, copies, False)
    if not cut <= improved < general or improved != case["pivot"]:
        raise AssertionError("Unexpected pivot ceiling for the uncentered slice space")
    print(f"d={d}, N={copies}, I: cut {cut}, pivot {improved}, general {general}, "
          f"repeated blocks {repeated_block}.")

    cert = DATA["one_sided_spanning"]["centered_three_copies"]
    a = symmetric_slices(3, True)
    words = np.stack([np.kron(np.kron(x, y), z) for x in a for y in a for z in a])
    # Position a reads the one-based row u. The last letter varies fastest.
    # All entries are integers in the adapted slice basis, also modulo two.
    stack = [words.reshape(125, 729)]
    for perm in cert["permutations_after_identity"]:
        np.testing.assert_array_equal(sorted(perm), np.arange(1, 28))
        stack.append(words[:, np.array(perm)-1, :].reshape(125, 729))
    check(len(stack), (729+125-1)//125)
    matrix = np.vstack(stack)
    for prime in cert["primes"]:
        ranks = [rank_mod_prime(matrix[:125*j], prime) for j in range(1, len(stack)+1)]
        np.testing.assert_array_equal(ranks, cert["ranks"])
        check(ranks[-1], 729)
        print(f"Unsigned centered permutations: ranks {ranks} modulo {prime}.")


def corner_densities(centered):
    """Count the one-letter laws and the 64 relative group-pair densities."""
    r = 2080 - int(centered)
    biased = [Fraction(0)] * 64
    uniform = [Fraction(0)] * 64
    for x, y in combinations_with_replacement(range(64), 2):
        if centered and y == 0:
            continue
        # Marginal when both corners take zero with probability 1/32.
        a = Fraction(33, 64) if centered and x == 0 else Fraction(1, 2)
        uniform[x] += a
        uniform[y] += 1-a
        # In the first two coordinates, prefer the earlier group.
        prob = (1 if x//8 < y//8 else
                Fraction(5, 8) if centered and x == 0 else Fraction(1, 2))
        biased[x] += prob
        biased[y] += 1-prob
    w = [Fraction(8*(64*(7-i) + 36 - int(centered and i == 0)), r) for i in range(8)]
    for x in range(64):
        if uniform[x]*64 != r or 64*biased[x]/r != w[x//8]:
            raise AssertionError("Corner marginal disagrees with the group count")
    return sorted((a*b for a, b in product(w, repeat=2)), reverse=True)


def example_corner_certificate():
    """Check the finite scalar certificate using rationals throughout.

    Integrate each positive affine part by clipping its interval. The box
    incidence and measure-zero arguments are proved in the article.
    """
    spec = DATA["polarization"]["corner_certificate"]
    c = Fraction(1249, 1250)
    contrast = Fraction(4, 66) - Fraction(62, 4158)
    if contrast != Fraction(190, 4158) or not 0 < Fraction(64, 4158) < contrast < Fraction(1, 20):
        raise AssertionError("Centered letter transition bound failed")
    if Fraction(2080, 2079)**10 > Fraction(201, 200):
        raise AssertionError("Word density bound failed")

    def integral(weights, z):
        total = Fraction(0)
        for i, w in enumerate(weights):
            left = Fraction(i, 64)
            right = max(left, min(Fraction(i+1, 64), (z-w/4)/c))
            total += (right-left) * (z-w/4-c*(left+right)/2)
        return total

    endpoints = spec["endpoints_percent"]
    if (len(endpoints) != 8 or endpoints[0] != 0 or endpoints[-1] != 100
            or 50 not in endpoints or endpoints != sorted(set(endpoints))):
        raise AssertionError("Intervals must cover [0,1] and split at 1/2")
    laws = [corner_densities(centered) for centered in (False, True)]
    slacks = []
    ceilings = []
    for low, high, scale, upper in zip(endpoints[:-1], endpoints[1:],
                                       spec["thresholds_per_thousand"],
                                       spec["integral_bounds_per_million"], strict=True):
        z = Fraction(scale, 1000)
        costs = [integral(weights, z) for weights in laws]
        ceilings.append(tuple(ceil(10**6*cost) for cost in costs))
        if max(ceilings[-1]) != upper:
            raise AssertionError("Wrong common upper bound for the two integrals")
        slope, lam = ((Fraction(1), Fraction(1, 20)) if high <= 50 else
                      (Fraction(201, 200), Fraction(1, 65)))
        if c/2 >= Fraction(3, 4)*(1-lam)*slope**2:
            raise AssertionError("Endpoint test requires concavity on each interval")
        for endpoint in (low, high):
            p = Fraction(endpoint, 100)
            q = 1-slope*(1-p)
            f = 2*q-q*q-lam*q*(1-q)
            margin = Fraction(3, 4)*f + z*p - c*(2*p-p*p/2)
            slack = margin - Fraction(upper, 10**6)
            if min(margin-cost for cost in costs) < 0 or slack < 0 or (slack == 0) != (p == 0):
                raise AssertionError("A corner certificate endpoint failed")
            slacks.append(slack)
    # Check every printed integer in the table, including the smaller integral.
    if ceilings != list(zip(spec["integral_ceilings_I"], spec["integral_ceilings_C"], strict=True)):
        raise AssertionError("Incorrect integral ceilings in the certificate table")
    for side, values in (("left", slacks[::2]), ("right", slacks[1::2])):
        if [floor(10**6*x) for x in values] != spec[side+"_slack_floors"]:
            raise AssertionError(f"Incorrect {side} endpoint floors")
    if min(slacks[1:]) != Fraction(*spec["minimum_positive_slack"]):
        raise AssertionError("Wrong minimum positive slack")
    print(f"Corner certificate: 14 common endpoint checks, minimum positive slack {min(slacks[1:])}.")
    for key, r in (("I", 2080), ("C", 2079)):
        ratios = [Fraction(4096, r)**n for n in range(7, 11)]
        intervals = [[ceil(v), ceil(v/c)] for v in ratios]
        if intervals != spec[key]:
            raise AssertionError("Incorrect wire interval")
        print(f"d=64, {key}: cut and two-coordinate ceiling at 7 to 10 copies {intervals}.")


def example_ordinary_certificate():
    """Four biased coordinates, exact integral sums and the ten-copy minimum."""
    spec = DATA["polarization"]["ordinary_certificate"]
    levels = dict(zip(spec["weights"], spec["counts"], strict=True))
    h = sorted(Counter(levels).elements())
    if len(h) != 64 or sum(h) != 4160 or any(sum(h[:k]) < k*(k+1) for k in range(65)):
        raise AssertionError("Letter quotas violate the matching inequalities")
    ends = np.cumsum(spec["counts"]).tolist()
    check([sum(h[:k])-k*(k+1) for k in ends], spec["prefix_slacks"])

    # Expand the eleven distinct quotas with their multiplicities. Equal
    # products occupy adjacent cells even when their factorizations differ.
    masses = Counter()
    for word in product(levels, repeat=4):
        masses[prod(word)] += prod(levels[i] for i in word)
    if (len(masses), sum(masses.values()), sum(H*m for H, m in masses.items())) != (
            1000, 64**4, 4160**4):
        raise AssertionError("Incorrect four-letter density")
    c = Fraction(39997, 40000)
    beta = Fraction(2, 5)
    if c/2 >= Fraction(192, 325):
        raise AssertionError("The slack must be concave")

    def integral(z):
        # Compare the positive-part formula to clipping each linear
        # segment at its zero and using the trapezoid rule (exact here).
        x = area = clipped = Fraction(0)
        for H, m in sorted(masses.items(), reverse=True):
            y = x + Fraction(m, 64**4)
            height = z - beta*Fraction(H, 65**4)
            area += (max(0, height-c*x)**2 - max(0, height-c*y)**2)/(2*c)
            end = max(x, min(y, height/c))
            clipped += (end-x)*(height-c*(x+end)/2)
            x = y
        if x != 1 or area != clipped:
            raise AssertionError("Inconsistent integral of the ordinary density")
        return area

    endpoints = spec["endpoints_percent"]
    if (len(endpoints) != 8 or endpoints[0] != 0 or endpoints[-1] != 100
            or endpoints != sorted(set(endpoints))):
        raise AssertionError("Expected seven contiguous intervals on [0,1]")
    slacks = []
    for lo, hi, t, upper in zip(endpoints[:-1], endpoints[1:], spec["thresholds_per_100000"],
                                spec["integral_ceilings_per_100000000"], strict=True):
        z = Fraction(t, 10**5)
        if ceil(10**8*integral(z)) != upper:
            raise AssertionError("Incorrect ordinary integral ceiling")
        for x in (lo, hi):
            p = Fraction(x, 100)
            f = 2*p - p**2 - p*(1-p)/65
            slack = (1-beta)*f + z*p - Fraction(upper, 10**8) - c*(2*p-p**2/2)
            if slack < 0 or (slack == 0) != (x == 0):
                raise AssertionError("Ordinary corner endpoint inequality failed")
            slacks.append(slack)
    for side, values in (("left", slacks[::2]), ("right", slacks[1::2])):
        if [floor(10**8*x) for x in values] != spec[side+"_slack_floors"]:
            raise AssertionError(f"Incorrect ordinary {side} endpoint floors")
    if min(slacks[1:]) != Fraction(*spec["minimum_positive_slack"]):
        raise AssertionError("Incorrect ordinary minimum positive slack")
    ratios = [Fraction(4096, 2080)**n for n in range(4, 11)]
    if [ceil(x) for x in ratios] != spec["minima"] or [ceil(x/c) for x in ratios] != spec["minima"]:
        raise AssertionError("The ordinary cut and refined upper ceiling must agree")
    if not (876*2080**10 < 4096**10 and 40000*4096**10 <= 39997*877*2080**10):
        raise AssertionError("Ordinary ten-copy integer comparison failed")
    print(f"Ordinary four-coordinate certificate: {len(masses)} products, "
          f"minimum positive slack {min(slacks[1:])}, ten-copy minimum {ceil(ratios[-1]/c)}.")


def check_balanced_marginal(slices, rank, centered):
    """Partial trace of the orthogonal projector onto the transformed slices."""
    d = slices.shape[-1]
    # Columns indexed by outputs span V on the input feature pair.
    x = slices.reshape(d*d, d*d)
    u = np.linalg.svd(x)[0][:, :rank]
    basis = u.T.reshape(rank, d, d)
    scale = np.eye(d)
    factor = np.eye(d*d)
    if centered:
        t = sqrt((d + 2) / (d - 2))
        e = np.ones((d, d)) / d
        c = np.eye(d) - e
        scale = np.eye(d) + (t - 1) * e
        basis = basis @ scale
        # On each output matrix unit M, retain C M C and select one mixed
        # component. After symmetrization and scaling it projects onto
        # (constant, j) + t (j, constant) in the adapted coordinates.
        units = np.eye(d*d).reshape(-1, d, d)
        images = c @ units @ c + 2/(1 + t*t) * e @ (units + t*units.transpose(0, 2, 1)) @ c
        factor = images.reshape(d*d, d*d).T
    orthogonal = np.linalg.qr(basis.reshape(rank, -1).T)[0].T.reshape(rank, d, d)
    check(np.einsum("aij,aik->jk", orthogonal, orthogonal), (rank / d) * np.eye(d))
    # Compare the explicit (I ⊗ B) X R with the independently computed projector.
    rows = orthogonal.reshape(rank, -1)
    check(np.kron(np.eye(d), scale) @ x @ factor, rows.T @ rows)


def example_polarization(rng):
    """Check the finite identities in the polarized Gram price bounds."""
    for s, d in [(2, 3), (5, 4)]:
        q, x, y = rng.normal(size=(3, s, d))
        c = np.eye(d) - np.ones((d, d)) / d
        e = np.eye(d) - c
        full = np.einsum("tu,ai,lb->taubil", np.eye(s), np.eye(d), np.eye(d))
        u = np.eye(d)[0] - np.eye(d)[1]
        witness = np.outer(u, np.ones(d))
        check(witness @ c, 0)
        check((witness + witness.T) @ c / 2, witness.T / 2)
        for centered, projector in enumerate((np.eye(d), c)):
            k = int(round(np.trace(projector)))
            # Orthonormal coordinates on the retained feature subspace.
            j = np.linalg.eigh(projector)[1][:, -k:]
            check(j @ j.T, projector)
            # B[t,a,u,b,i,l] multiplies X[t,a] Y[u,b] to yield output[i,l].
            b = np.einsum("tu,ai,lb->taubil", np.eye(s), np.eye(d), projector)
            swap = b.transpose(2, 3, 0, 1, 4, 5)
            sym = (b + swap) / 2
            check(np.einsum("taubil,ta,ub->il", sym, q, q), q.T @ q @ projector)
            m = x.T @ y
            check(np.einsum("taubil,ta,ub->il", sym, x, y), (m + m.T) @ projector / 2)
            # Joint map on the two output indices of the full multiplication.
            check((full + full.swapaxes(-2, -1)) @ projector / 2, sym)
            rank = d * (d + 1) // 2 - centered
            check(np.linalg.matrix_rank(sym.reshape(-1, d * d)), rank)
            check_balanced_marginal(sym[0, :, 0], rank, centered)
            for tensor, expected in ((b, s*k), (sym, s*d)):
                second = tensor.transpose(2, 3, 0, 1, 4, 5).reshape(s*d, -1)
                check(np.linalg.matrix_rank(second), expected)
            z = sym + sym.swapaxes(-2, -1) @ e if centered else sym
            action = z[0, :, 0].reshape(d * d, d * d)
            check(action, action.T)
            check(action @ action, action)
            check(np.trace(action), rank)
            check(np.vdot(z, full), s * rank)
            check(np.vdot(z, z), s * rank)
            check(np.vdot(z, full)**2 / (np.vdot(z, z) * np.vdot(full, full)),
                  rank / d**2)
            check(np.vdot(b, b), s * d * k)
            check(np.vdot(b, swap), s * k)
            cosine2 = np.vdot(sym, b)**2 / (np.vdot(sym, sym) * np.vdot(b, b))
            check(cosine2, (d + 1) / (2 * d))

            # Restrict both ends of the projected wire. This contraction
            # preserves the inner product and cannot increase the norm.
            reduced = np.einsum("taubil,bx,ly->tauxiy", sym, j, j)
            target = np.einsum("tu,ai,xy->tauxiy", np.eye(s), np.eye(d), np.eye(k))
            check(np.vdot(reduced, target), np.vdot(sym, b))
            if np.linalg.norm(reduced) > np.linalg.norm(sym) + 1e-11:
                raise AssertionError("Isometric projection expanded the array")
    for centered in (0, 1):
        for d in (*range(3, 11), 64):
            rank = d * (d + 1) // 2 - centered
            derivative = log2(rank) - sqrt(3) * log2(d)
            if (derivative < 0) != (d <= 8 + centered):
                raise AssertionError("Unexpected sign for the star bound derivative")
    print("Independent inputs, output maps, slice ranks and projected overlaps passed.")
    case = DATA["polarization"]
    s, d = case["s"], case["d"]
    w = log2(s * d**2)
    for centered, key in enumerate(("I", "C")):
        rank = d * (d + 1) // 2 - centered
        correlation = w - 1.5 * log2(d**2 / rank)
        spanning = log2(s * rank)
        # Counts include two endpoint occurrences for each loop.
        endpoints = Counter()
        codes = set()
        for i, j in combinations_with_replacement(range(d), 2):
            if centered and i == j == 0:
                continue
            endpoints.update((i, j))
            codes.add(3**i + 3**j)
        if len(codes) != rank or sum(endpoints.values()) != 2*rank:
            raise AssertionError("Feature weights or oriented counts disagree")
        mu = [endpoints[i]/(2*rank) for i in range(d)]
        tight = log2(s) - sum(x*log2(x) for x in mu) + .5*log2(rank)
        if centered:
            check(round(tight, 6), case[key]["uniform_lower"])
            x = 2/(d+1)
            law = [x/(d-1)]*(d-1) + [(1-x)/(rank-d+1)]*(rank-d+1)
            inputs = [x/2] + [(1-x/2)/(d-1)]*(d-1)
            bound = log2(s)-sum(p*log2(p) for p in inputs)-sum(p*log2(p) for p in law)/2
            check(bound, log2(s*(d*d-1))+.5*log2((d+1)/(2*d)))
            assert bound > tight
            tight = bound
        if not correlation < spanning < tight <= w:
            raise AssertionError("Inconsistent price bounds")
        check(round(tight, 6), case[key]["tight_lower"])
        independent = log2(s * d * (d - centered))
        check(rank, case[key]["rank"])
        check(round(independent, 6), case[key]["independent"])
        check(round(correlation, 6), case[key]["correlation_lower"])
        check(round(spanning, 6), case[key]["spanning_lower"])
        check(w, case[key]["upper"])
        print(f"Polarization {key}: independent {independent:.6f}, rank {rank}, "
              f"correlation lower {correlation:.6f}, spanning {spanning:.6f}, "
              f"tight support {tight:.6f}, upper {w:g}")


def softmax(scores):
    masses = np.exp(scores - scores.max())
    return masses / masses.sum()


def attention(query, keys, operator):
    return softmax(query @ operator @ keys.T / sqrt(query.size))


def example_head_bound(rng):
    """Matched inputs in (7.5) and (7.6), including a singleton support."""
    penalty = 4.
    p = softmax(np.array([0., -penalty]))
    q = softmax(np.array([0., 1. - penalty]))
    check(softmax(np.array([0.])), [1.])
    check([p[0], q[0]], 1 / (1 + np.exp([-penalty, 1. - penalty])))
    if not p[0] > q[0]:
        raise AssertionError("A finite mask penalty must retain the excluded score")

    def op(a):
        return np.linalg.norm(a, ord=2)

    for k in (1, 2, 5):
        for d in (2, 4, 9):
            center = np.eye(k) - np.ones((k, k)) / k
            for _ in range(12):
                query = rng.normal(size=d)
                keys = rng.normal(size=(k, d))
                values = rng.normal(size=(k, 3))
                g, c = rng.normal(size=(2, d, d))
                dp = attention(query, keys, g) - attention(query, keys, c)
                delta = query @ (g - c) @ keys.T @ center / sqrt(d)
                check(dp @ values, dp @ center @ values)
                bounds = [op(dp @ values), 0.5 * op(delta) * op(center @ values),
                          op(query) * op(g - c) * op(center @ keys) *
                          op(center @ values) / (2 * sqrt(d))]
                if op(dp) > op(delta) / 2 + 1e-12 or np.any(np.diff(bounds) < -1e-11):
                    raise AssertionError(f"Centered head bound failed: {bounds}")
    t = .0001
    change = softmax(np.array([t, -t])) - np.array([.5, .5])
    ratio = op(change) / (sqrt(2)*t)
    check(ratio, np.tanh(t) / (2*t))
    np.testing.assert_allclose(ratio, .5, rtol=1e-8, atol=0)
    check(abs(change @ np.array([1., -1.])), sqrt(2)*op(change))
    # Both bounds are tight in the same example, including the factors
    # arising from the centered keys and values.
    d = 4
    e = np.eye(d)[0]
    query = sqrt(d) * e
    keys = np.stack([e, -e])
    values = np.array([[1.], [-1.]])
    center = np.eye(2) - np.ones((2, 2)) / 2
    g = t * np.outer(e, e)
    change = attention(query, keys, g) - attention(query, keys, np.zeros_like(g))
    gap = op(change @ values)
    delta = query @ g @ keys.T @ center / sqrt(d)
    check(gap, np.tanh(t))
    check(op(delta) * op(center @ values) / 2, t)
    check(op(query) * op(g) * op(center @ keys) * op(center @ values) / (2 * sqrt(d)), t)
    np.testing.assert_allclose(gap / t, 1., atol=0, rtol=1e-8)
    print("Finite mask penalty, centered head bounds and simultaneous sharpness passed.")


def example_attention():
    eye = np.eye(2)
    first, second = eye
    case = DATA["sign_flip"]
    q = sqrt(2) * np.array(case["query_before_scaling"])
    keys = np.array(case["keys"])
    p = attention(q, keys, eye)
    flipped = attention(q, keys, -eye)
    check(p, flipped[::-1])
    check(p[0], 1 / (1 + np.exp(-2)))
    check(np.round([p[0], flipped[0]], 3), case["first_key_probabilities"])
    print(f"Sign flip: first key {p[0]:.6f} -> {flipped[0]:.6f}")

    # Nonzero constant logit shift, nonconstant shift and singleton support.
    for allowed, equal in [(np.array([[1, 0], [1, 2]]), True),
                           (keys, False), (keys[:1], True)]:
        k = len(allowed)
        center = np.eye(k) - np.ones((k, k)) / k
        delta = q @ (eye - (-eye)) @ allowed.T @ center / sqrt(len(q))
        weights = attention(q, allowed, eye)
        changed = attention(q, allowed, -eye)
        if np.allclose(delta, 0) != equal or np.allclose(weights, changed) != equal:
            raise AssertionError("Centered-logit criterion failed")
        # Identical value rows hide a change in weights.
        check(weights @ np.ones((k, 2)), changed @ np.ones((k, 2)))

    # A repeated row has zero width. Its common value survives the readout.
    rows = np.repeat(np.array([[[1., 1.]], [[2., 1.]]]), 2, axis=1)
    check(rows[:, 0] - rows[:, 1], 0)
    operators = synthetic_readout(rows)
    if not np.all(operators[1, :, 0] > operators[0, :, 0]):
        raise AssertionError("Readout failed to distinguish the common rows")
    print("Centered logits, value nullspace and collapsed-row readout passed.")

    base = np.full((3, 3), 2.0)
    powers = np.eye(3)
    check(base**powers, np.ones((3, 3)) + np.eye(3))
    check([np.linalg.matrix_rank(x) for x in (base, base**powers)], [1, 3])
    check(np.linalg.eigvalsh([[1, 2], [2, 1]]), [-1, 3])

    full, cut = np.diag([3, 1]), np.diag([3, 0])
    check(np.linalg.norm(full - cut) / np.linalg.norm(full), 1 / sqrt(10))
    keys = np.stack([second, -second])
    q = sqrt(2) * second
    check(attention(q, keys, full), p)
    check(attention(q, keys, cut), [0.5, 0.5])
    check(attention(sqrt(2) * first, eye, full), attention(sqrt(2) * first, eye, cut))


def synthetic_readout(rows):
    """Entrywise operator used throughout the controlled width comparisons."""
    return rows**2 / (1 + np.exp(-rows)) + 1e-9


def example_selected_head():
    """A single row index for all contexts under the local attention bound."""
    spec = DATA["selected_head"]
    rng = np.random.default_rng(spec["seed"])
    for d in spec["widths"]:
        for _ in range(spec["families_per_width"]):
            losses, bounds = np.zeros((2, d))
            total = 0.
            for j, weight in enumerate(spec["weights"]):
                k = j+1
                a = rng.standard_normal((d, d))
                if j == 2:
                    a[:] = a[0]  # empty set of nonzero readout secants
                keys, values = rng.normal(size=(k, d)), rng.normal(size=(k, 3))
                query = rng.normal(size=d)
                b = (np.linalg.norm(query) * np.linalg.norm(center_differences(keys), 2)
                     * np.linalg.norm(center_differences(values), 2) / (2*sqrt(d)))
                g = synthetic_readout(a)
                native = attention(query, keys, g)
                copied = np.repeat(a[:, None, :], d, axis=1)
                ops = synthetic_readout(copied)
                lengths = np.linalg.norm(a-copied, axis=(1, 2))
                gaps = np.linalg.norm(g-ops, ord=2, axis=(1, 2))
                secants = np.divide(gaps, lengths, out=np.zeros_like(gaps), where=lengths != 0)
                scale = b*secants.max()
                err = np.array([np.linalg.norm((native-attention(query, keys, op))@values)
                                for op in ops])
                if np.any(err > scale*lengths+1e-12):
                    raise AssertionError("Local readout bound failed")
                losses += weight*err**2
                bounds += weight*(scale*lengths)**2
                total += 2*weight*scale**2*np.sum(center_differences(a)**2)
            check(bounds.mean(), total)
            # Choose once, after summing over all contexts.
            if losses[bounds.argmin()] > total+1e-12:
                raise AssertionError("Selected index failed the joint head bound")
    print("One weighted row index passed the local head bound across contexts.")


def example_matched_readout():
    """Same width and operator error, different output on the active directions."""
    case = DATA["matched_readout"]
    t = case["t"]
    mu = np.ones(3)
    e = np.eye(3)[0]
    query, keys, values = sqrt(3)*e, np.stack([e, -e]), np.stack([e, np.zeros(3)])

    cache = synthetic_readout(np.ones((3, 3)))
    cached = attention(query, keys, cache)
    check(round(cached[0], 6), case["cached_first_key"])
    errors, probabilities = [], []
    for v in np.array(case["directions"]):
        a = np.stack([mu + t*v, mu - t*v, mu])
        check(a.mean(axis=0), mu)
        check(np.sum((a-mu)**2), 4*t*t)
        distances = np.linalg.norm(a[:, None] - a[None, :], axis=-1)
        check(distances.max(), 2*sqrt(2)*t)
        check(np.triu(distances).sum()/2, distances.max())
        g = synthetic_readout(a)
        errors.append(np.linalg.norm(g-cache, ord=2))
        p = attention(query, keys, g)
        check(p @ values, p[0]*e)
        probabilities.append(p[0])
    check(errors[0], errors[1])
    check(round(errors[0], 6), case["operator_error"])
    check(np.round(probabilities, 6), case["native_first_key"])
    check(probabilities[1], cached[0])
    if probabilities[0] <= cached[0]:
        raise AssertionError("Expected a larger first-key probability in direction e1-e2")
    print(f"Matched readouts: operator error {errors[0]:.6f}, "
          f"first-key probabilities {probabilities[0]:.6f} and {probabilities[1]:.6f}.")


def example_rows():
    line = np.array([[-1 / sqrt(2), 0], [0, 0], [1 / sqrt(2), 0]])
    triangle = np.array([[0, 0], [1, 0], [0.5, sqrt(3) / 2]])
    for x, width in [(line, sqrt(2)), (triangle, 1.5)]:
        lengths = np.linalg.norm(x[:, None] - x[None, :], axis=-1)
        energy = np.sum((x - x.mean(axis=0)) ** 2)
        check(energy, 1)
        check(energy, np.triu(lengths**2).sum() / len(x))
        # Three points, allowing a degenerate triangle.
        check(np.triu(lengths).sum() / 2, width)
        print(f"Rows: energy {energy:.6f}, common bit {width:.6f}")
    for m in [2, 10, 100]:
        rows = np.tile([-1, 1], m // 2) / sqrt(m)
        check(rows @ rows, 1)
        check(np.ptp(rows), 2 / sqrt(m))


def example_population_bounds():
    """Test the sharp lower endpoint and the storage inequality on exact widths."""
    for d in (2, 3, 4, 5, 11, 64):
        for k in range(1, d):
            rows = np.arange(d) < k
            energy = np.sum((rows - rows.mean())**2)
            check(energy, k*(d-k)/d)
            # A segment of length one has population width one.
            ratio = 1/sqrt(energy)
            lower = sqrt(d/(d*d//4))
            if not lower-1e-12 <= ratio <= 1.5:
                raise AssertionError("Population width outside the interval")
            if k == d//2:
                check(ratio, lower)
    # For three labeled planar points, half the perimeter is also correct
    # for collinear and repeated points. Scale coordinates to gap units to
    # avoid cancellation in the difference of two close widths.
    def width3(x):
        return np.linalg.norm(x - np.roll(x, 1, axis=0), axis=1).sum()/2

    # Adding zero rows does not change this equilateral convex hull.
    triangle = np.array([[1., 0.], [-.5, sqrt(3)/2], [-.5, -sqrt(3)/2]])
    for d in (3, 4, 64):
        rows = np.pad(triangle, ((0, d-3), (0, 0)))
        check(width3(triangle)/np.linalg.norm(center_differences(rows)), 1.5)
    for fmt in (np.float16, np.float32, np.float64):
        unit = float(np.finfo(fmt).eps)
        stored = np.array([[2., 4.], [6., 2.], [4., 6.]])
        e = np.array([[.25, -.375], [-.125, .25], [.375, .125]])
        recorded = (1. + unit*stored).astype(fmt)
        # Keep the pre-storage value exact even at a binary64 rounding cell.
        for value, offset, delta in zip(recorded.flat, stored.flat, e.flat, strict=True):
            exact = 1 + Fraction(unit)*Fraction(float(offset+delta))
            if abs(exact-Fraction(float(value))) >= Fraction(unit)/2:
                raise AssertionError("Perturbation outside the rounding cell")
        change = abs(width3(stored+e) - width3(stored))
        bound = 1.5*np.linalg.norm(e-e.mean(axis=0))
        if not 0 < change <= width3(e) <= bound <= 1.5*sqrt(e.size/4):
            raise AssertionError("Width error exceeded the storage bound")
    print("Population width benchmarks and storage bounds passed.")


def example_row_diagnostics():
    # All 2,016 pairs are duplicates. No pair contributes a secant.
    u = np.full((64, 64), .1, dtype=np.float16)
    a = np.full_like(u, .2, dtype=np.float32)
    info = row_diagnostics(u, a)
    np.testing.assert_equal(info["empty"], True)
    check([info["pairs"], info["input_equal_pairs"], info["output_equal_pairs"]], 2016)
    np.testing.assert_equal([info["input_format"], info["output_format"]], ["float16", "float32"])
    check([info[k] for k in ("max_secant", "zero_secants", "centered_norm")], 0.)
    check([info[k] for k in ("collision_pairs", "max_collision_gap", "collision_norm",
                              "all_pairs_bound")], 0.)
    # All inputs coincide but the outputs disagree. Empty does not imply consistency.
    a[-1, 0] += 1
    conflict = row_diagnostics(u, a)
    np.testing.assert_equal(conflict["empty"], True)
    np.testing.assert_equal(conflict["all_pairs_bound"], None)
    check(conflict["collision_pairs"], 63)
    check(conflict["collision_norm"], conflict["centered_norm"])
    a.fill(.2)
    # Distinct inputs can agree at the output, even with no empty set.
    u[-1, 0] += 1
    info = row_diagnostics(u, a)
    np.testing.assert_equal(info["empty"], False)
    check([info["zero_secants"], info["max_secant"]], [63, 0])
    check([info["collision_pairs"], info["all_pairs_bound"]], 0.)
    u = np.array([[0., 0.], [0., 0.], [1., 0.], [2., 0.]])
    a = np.array([[0., 0.], [0., 0.], [0., 0.], [0., 3.]])
    info = row_diagnostics(u, a)
    check([info[k] for k in ("input_distinct_rows", "input_repeats", "input_equal_pairs")],
          [3, 1, 1])
    check([info[k] for k in ("output_distinct_rows", "output_repeats", "output_equal_pairs")],
          [2, 2, 3])
    check([info["zero_secants"], info["max_secant"], info["centered_norm"]],
          [2, 3, np.linalg.norm(a-a.mean(axis=0))])
    check(info["all_pairs_bound"], 3.)
    # Only the input is rounded. Two eligible pairs remain, both with ratio one.
    u = np.zeros((3, 3))
    u[:, 0] = [0., 2.**-26, 1.]
    a = np.zeros_like(u)
    a[:, 0] = [1., -1., 0.]
    check(row_diagnostics(u, a)["all_pairs_bound"], 2.**27)
    saved = u.astype(np.float16)
    info = row_diagnostics(saved, a)
    np.testing.assert_equal(info["empty"], False)
    np.testing.assert_equal(info["all_pairs_bound"], None)
    check([info["collision_pairs"], info["max_collision_gap"], info["max_secant"]], [1, 2, 1])
    check(info["collision_norm"]**2, 4/3)
    energy = np.sum(center_differences(saved)**2)
    check(info["centered_norm"]**2, info["max_secant"]**2*energy + info["collision_norm"]**2)
    # Equal marginal duplicate counts cannot tell whether the repeated pairs coincide.
    for out, expected in ((saved, 0), (saved[[0, 2, 1]], 1)):
        info = row_diagnostics(saved, out)
        check([info["input_equal_pairs"], info["output_equal_pairs"],
               info["collision_pairs"]], [1, 1, expected])
    # A nonzero subnormal remains a distinct input even if its square vanishes.
    tiny = np.array([[0.], [np.finfo(float).smallest_subnormal]])
    check(row_diagnostics(tiny, tiny)["max_secant"], 1.)
    with np.testing.assert_raises_regex(FloatingPointError, "underflowed"):
        row_diagnostics(4*np.arange(2.)[:, None], tiny)
    # Two gaps of this size have an unrepresentable norm before division by sqrt(3).
    large = 1.4e308
    info = row_diagnostics(np.zeros((3, 1)), np.array([[0.], [0.], [large]]))
    np.testing.assert_equal(info["all_pairs_bound"], None)
    check(info["collision_norm"] / large, sqrt(2/3))
    check(info["centered_norm"] / large, sqrt(2/3))


def example_width_controls():
    """Separate geometric shape from dependence on a finite direction panel."""
    case = DATA["width_controls"]
    e1, e2 = np.eye(4)[:2]
    for v, squared in zip((e1, e2), case["width_squared"], strict=True):
        rows = np.stack((e1, v/2, -e1, -v/2))
        check(rows.mean(axis=0), 0.)
        check(np.sum(rows**2), case["energy"])
        check(np.linalg.norm(rows[:, None] - rows[None, :], axis=-1).max(), case["diameter"])
        # This cyclic order traces the hull, going out and back on the segment.
        width = np.linalg.norm(rows - np.roll(rows, 1, axis=0), axis=1).sum() / 2
        check(width**2, squared)

    rng = np.random.default_rng(case["seed"])
    g = rng.standard_normal((case["panel_size"], 3))
    t = DATA["matched_readout"]["t"]
    ratios = []
    for v in np.array(DATA["matched_readout"]["directions"]):
        rows = np.stack((t*v, -t*v, np.zeros_like(v)))
        estimate = sqrt(np.pi/2) * np.ptp(rows @ g.T, axis=0).mean()
        ratios.append(estimate / (2 * t * np.linalg.norm(v)))
    check(np.round(ratios, 3), case["segment_ratios"])
    print(f"Shape controls passed. Segment estimates / truth: {ratios[0]:.3f}, {ratios[1]:.3f}.")


def example_scaled_pairs():
    """Check lengths in units of the input spacing, before squaring small data."""
    for dtype in (np.float16, np.float32, np.float64):
        h = float(np.finfo(dtype).smallest_subnormal)
        u = np.zeros((64, 64), dtype=dtype)
        a = np.zeros_like(u)
        u[-1, 0], a[-1] = 2*h, h
        r = row_diagnostics(u, a)
        np.testing.assert_equal([r["collision_pairs"], r["input_equal_pairs"],
                                 r["max_secant"], r["all_pairs_bound"]], [0, 1953, 4., 4.])
        dist, i, j = diameter_pair(a)
        np.testing.assert_equal([dist/h, i, j], [8., 0, 63])
        # The exact sum in spacing units is 63*(8**2)/64 = 63.
        np.testing.assert_equal(r["centered_norm"], sqrt(63)*h)
        u.fill(0.)
        r = row_diagnostics(u, a)
        if not r["empty"] or r["collision_pairs"] != 63 or r["all_pairs_bound"] is not None:
            raise AssertionError("A conflicting repeated input was missed")
        np.testing.assert_equal([r["max_collision_gap"], r["collision_norm"]],
                                [8*h, sqrt(63)*h])

    h = float(np.finfo(float).smallest_subnormal)
    x = np.array([[0., 0.], [h, h]])
    # The two correctly rounded lengths h and 3h would give the wrong ratio.
    np.testing.assert_equal(row_diagnostics(x, 2*x)["max_secant"], 2.)
    # Two lengths round to the same value. Select the longer one before rounding.
    cloud = np.array([[0., 0.], [h, 0.], [h, h]])
    np.testing.assert_equal(diameter_pair(cloud)[1:], (0, 2))
    large = np.array([[1.4e308, 1.4e308], [0., 0.]])
    np.testing.assert_equal(row_diagnostics(large, large)["max_secant"], 1.)
    with np.testing.assert_raises(FloatingPointError):
        diameter_pair(large)
    with np.testing.assert_raises(FloatingPointError):
        row_diagnostics(large, -large + np.array([[0.], [1.4e308]]))
    print("Scaled stored pairs: ratios 4 and 2, diameter, conflicts and range checks passed.")


def example_adjusted_width():
    """Ties, invariance, exact segment widths and the sign of the correction."""
    rows = np.array([[1., 0.], [0., 1.], [0., -1.], [-1., 0.]])
    g = np.random.default_rng(DATA["seed"]).normal(size=(128, 4))
    endpoints = diameter_pair(rows)
    check(endpoints, [2, 0, 3])  # both (0,3) and (1,2) attain diameter two
    # Exact comparison matters here. An absolute tolerance would accept zero.
    sizes = np.array([1e-200, 1e200])
    dist, i, j = diameter_pair(np.stack([np.diag([0., t]) for t in sizes]))
    np.testing.assert_array_equal(dist, sizes)
    np.testing.assert_array_equal([i, j], [[0, 0], [1, 1]])
    raw, adj = paired_widths(row_factor(rows), g, endpoints)
    check(raw, projected_width(row_factor(rows), g))
    moved = rows @ np.array([[0., -1.], [1., 0.]]) + [2., -3.]
    check(paired_widths(row_factor(moved), g, diameter_pair(moved)), [raw, adj])
    constant = np.ones((4, 3))
    check(diameter_pair(constant), [0., 0., 1.])
    check(paired_widths(row_factor(constant), g, diameter_pair(constant)), [0., 0.])
    segment = np.array([[1., 0.], [0., 0.], [-1., 0.], [-.5, 0.]])
    _, single = paired_widths(row_factor(segment), g[:1], diameter_pair(segment))
    check(single, 2.)
    # For 100 pairs of opposite unit vectors the covariance upper bound
    # falls below half the variance of the selected gap.
    if not sqrt(48/100) < 2*(1-2/pi):
        raise AssertionError("Incorrect sign for the variance counterexample")
    # Cross-panel inner products give the same unbiased squared spread.
    panels = np.array([[1., -1.], [-1., 1.]])
    check(residual_diagnostics(panels), [0., sqrt(2), -1.])
    check(residual_diagnostics(panels+[[-1.], [2.]])[2], -1.)
    with np.testing.assert_raises(ValueError):
        residual_diagnostics(panels[:1])


def example_exact_diameter():
    """An exact tie with unequal floating mantissas and a fixed panel."""
    case = DATA["diameter_tie"]
    a = np.array(case["rows"], dtype=float)
    g = np.array([case["direction"]], dtype=float)
    check([np.sum((a[i]-a[j])**2) for i, j in combinations(range(3), 2)],
          case["squared_distances"])
    for dtype in (np.float16, np.float32, np.float64):
        batch = np.stack([a[:, perm] for perm in permutations(range(3))]).astype(dtype)
        endpoints = diameter_pair(batch)
        np.testing.assert_array_equal(endpoints[1], np.zeros(6))
        np.testing.assert_array_equal(endpoints[2], np.ones(6))
        check(endpoints[0], sqrt(85))
        raw, adjusted = paired_widths(row_factor(batch), g, endpoints)
        check(raw, case["raw"])
        np.testing.assert_allclose(adjusted, sqrt(85), atol=1e-12, rtol=0)
    _, later = paired_widths(row_factor(a), g, (sqrt(85), 0, 2))
    check(later, case["later_adjustment"])
    # Verify the index decision against independent, exact Fraction arithmetic.
    rng = np.random.default_rng(case["batch_seed"])
    records = np.ldexp(rng.integers(-100, 101, (100, 7, 4)).astype(float),
                       rng.integers(-1074, 950, (100, 7, 4)))
    _, left, right = diameter_pair(records.reshape(10, 10, 7, 4))
    for record, i, j in zip(records, left.flat, right.flat, strict=True):
        rows = [list(map(Fraction, row)) for row in record]
        lengths = [sum((x-y)**2 for x, y in zip(u, v)) for u, v in combinations(rows, 2)]
        first = list(combinations(range(len(rows)), 2))[lengths.index(max(lengths))]
        if (i, j) != first:
            raise AssertionError("Diameter pair differs from exact rational comparison")
    print(f"Diameter tie: pair (0, 1), adjusted {adjusted[0]:.6f}, later pair {later:.6f}.")


def example_storage_floor():
    """Two rows: exact equality at one spacing, resolved variation at two.

    Work in rational units so that even the square of a subnormal gap
    survives. These are controls for the proposed diagnostic, not inference.
    """
    def gap(x):
        fmt = type(x)
        neighbors = (np.nextafter(x, fmt(-np.inf)), np.nextafter(x, fmt(np.inf)))
        return max(abs(Fraction(float(y)) - Fraction(float(x)))
                   for y in neighbors if np.isfinite(y))

    for fmt in (np.float16, np.float32, np.float64):
        for base in (fmt(0), fmt(1), fmt(-1)):
            # Move away from zero at a binade boundary, using the larger gap.
            outward = fmt(-np.inf if base < 0 else np.inf)
            other = base
            for steps in range(3):
                # A has two constant rows [base, base] and [other, other].
                energy = (Fraction(float(base)) - Fraction(float(other)))**2
                floor_energy = (gap(base)**2 + gap(other)**2) / 2
                if floor_energy <= 0 or energy != steps**2 * floor_energy:
                    raise AssertionError("Incorrect storage energy classification")
                other = np.nextafter(other, outward)
    print("Storage floor: identical rows, equality and above-floor energy passed.")


def example_operator_scales():
    """Test the analytic control even when unscaled squaring is out of range."""
    eye = np.eye(2)
    zero = np.zeros_like(eye)
    G = np.diag([1., 0.])
    for j in (-550, 0, 513):
        q = np.ldexp(eye[0], j)
        K = np.ldexp(np.array([eye[0], -eye[0]]), -j)
        y = score_rms(q, K, G, zero)
        np.testing.assert_allclose(y, 1/sqrt(2), rtol=2e-15, atol=0.)
        np.testing.assert_allclose(operator_controls(G, zero, q, K), [1,y,y],
                                   rtol=2e-15, atol=0.)
    # Scaling K before centering would lose the second coordinate.
    K = np.array([[2.**1000, 2.**-550], [2.**1000, -2.**-550]])
    q = np.ldexp(eye[1], 550)
    np.testing.assert_allclose(operator_controls(eye-G, zero, q, K), [1, y, y],
                               rtol=2e-15, atol=0.)
    for keys in (K[:1], np.repeat(K[:1], 2, axis=0)):
        np.testing.assert_array_equal(operator_controls(G, zero, q, keys), [1., 0., 0.])
    np.testing.assert_array_equal(operator_controls(G, zero, 0*q, K), [1., 0., 0.])
    np.testing.assert_allclose(operator_controls(G, G, q, K), [0., y, 0.], rtol=2e-15, atol=0.)
    for args in [(eye*2.**1023, -eye*2.**1023, q, K),
                 (G, zero, np.ldexp(eye[1], -600), K),
                 (eye*2.**1000, zero, eye[0]*2.**60, eye),
                 (G, zero, q, np.diag([2.**750, 2.**-750]))]:
        with np.testing.assert_raises(FloatingPointError):
            operator_controls(*args)
    rng = np.random.default_rng(36)
    for _ in range(200):
        d, k = int(rng.integers(2, 9)), int(rng.integers(2, 13))
        G, c = rng.normal(size=(2, d, d))
        q, K = rng.normal(size=d), rng.normal(size=(k,d))
        y = score_rms(q, K, G, c)
        u = np.linalg.norm(G-c, 2)
        v = np.linalg.norm(q)*np.linalg.norm(center_differences(K), 2)/sqrt(d*k)
        for j in (-550, 0, 513):
            actual = operator_controls(G, c, np.ldexp(q,j), np.ldexp(K,-j))
            np.testing.assert_allclose(actual, [u,v,u*v], rtol=1e-13, atol=0.)
            assert y <= actual[2]*(1+1e-13)
    print("Sensitivity controls passed both extreme exponents and 600 reciprocal scale checks.")


def example_column_units():
    """Change the units of row geometry while keeping the score target fixed."""
    spec = DATA["width_regression"]
    rng = np.random.default_rng(852)
    n = sum(spec["split_sizes"])
    x = rng.uniform(.1, .9, size=n)
    energy = 1.e-12*x
    diameter = np.sqrt(energy) * (1 + .1*x)
    base = np.column_stack((np.full(n,128.), energy, np.sqrt(energy), diameter, .2*diameter))
    width = diameter * (1 + .02*rng.random(n))
    target = 2*x + rng.random(n)
    ref = {}
    original, dropped, residual = compare(base, diameter, width, target, spec,
        width_source="svd", relative=False, diagnostics=ref)
    for factor in (2.**-12, 2.**12):
        scales = np.array([1., factor**2, factor, factor, factor])
        settings = dict(spec, cutoff=factor*spec["cutoff"], base_cutoffs=scales*spec["cutoff"])
        info = {}
        values, omitted, r = compare(base*scales, diameter*factor, width*factor, target,
            settings, width_source="svd", relative=False, diagnostics=info)
        assert omitted == dropped
        for stage in ("fit", "refit"):
            for name in ("base", "width", "residual", "duplicate"):
                np.testing.assert_array_equal(ref[stage][name]["omitted"], info[stage][name]["omitted"])
            rows = slice(sum(spec["split_sizes"][:1 if stage == "fit" else 2]))
            std = designs(base, diameter, width, rows, spec["cutoff"], width_source="svd")[0]
            transformed = designs(base*scales, diameter*factor, width*factor, rows,
                settings["cutoff"], base_cutoffs=settings["base_cutoffs"], width_source="svd")[0]
            for name in std:
                check(transformed[name], std[name])
        for name in values:
            check(values[name], original[name])
        check(r/factor, residual)
    print("Per-column unit changes preserve screening, standardized designs and gains.")


def example_penalty_precision():
    """Resolved scores, a close comparison and a signed assessment reversal."""
    import ridge_reference as ref

    cfg = DATA["width_regression"]
    grid = cfg["penalties"]
    b = np.arange(136) % 2
    base = np.tile([64, 25/8, np.sqrt(25/8), 2., 0.], (136, 1))
    e = np.eye(4)[0]
    ops = [2*np.outer(e, v) for v in np.eye(4)[:2]]
    cache = np.mean(ops, axis=0)

    def trial(z, winner, assessment=15/32):
        y = np.r_[b[:48], np.where(b[48:72], z, .125), b[72:]*assessment]
        for j, op in enumerate(ops):
            for v in np.unique(y[b == j]):
                assert score_rms(2*v*e, np.tile([e, -e], (32, 1)), op, cache) == v
        stats = {}
        gain, _, _ = compare(base, base[:, 3], 2.+b/2, y, cfg,
                             relative=False, diagnostics=stats)
        d = stats["comparison"]
        assert d["base"]["penalty"] == grid[0] and gain["duplicate"] == 0.
        assert len(set(d["base"]["exact_validation_mse"])) == 1
        assert d["base"]["exact_validation_mse"] == d["duplicate"]["exact_validation_mse"]
        w = d["width"]
        assert w["fit_kept"] and w["refit_kept"] and w["penalty"] == grid[winner]
        c = [Fraction(1, 2)/(1+Fraction(t)) for t in grid]
        r = Fraction(z)-Fraction(1, 8)
        assert len(w["paired_gaps"]) == 6
        assert Fraction(w["paired_gaps"][0, 1]) == (c[0]-c[1])*(c[0]+c[1]-r)
        assert min(w["validation_mse"][2:]) > .06
        slopes = [a*(2+r)/3 for a in c]
        gains = [s*(Fraction(assessment)-s) for s in slopes]
        assert gain["width"] == float(gains[winner])
        return w, gains

    case = cfg["penalty_ranking"]
    z = float.fromhex(case["validation_high_hex"])
    w, gains = trial(z, 0)
    assert w["validation_mse"] == case["exact_mse_rounded"]
    assert list(map(float, gains)) == case["signed_assessment_gains"]
    observed = case["binary64_mse_observed"]
    assert observed[0] > observed[1] and w["validation_mse"][0] < w["validation_mse"][1]
    assert ((0, 1) in w["ranking_changes"]) == (w["binary64_mse"][0] >= w["binary64_mse"][1])
    assert trial(z, 0, 1.)[0]["paired_gaps"] == w["paired_gaps"]
    trial(nextafter(z, -inf), 1)
    trial(nextafter(z, inf), 0)
    # Even if a floating implementation orders these differently, the exact
    # choice and the range for a deliberately unresolved pair are invariant.
    keep = ref.survivors(4, {(2, 0): .01, (3, 0): .02, (0, 1): -1, (1, 0): -1})
    assert keep == (0, 1)
    risks = {k: [1-gains[k]] for k in keep}
    result = ref.gain_range([(0, v) for v in keep], {0: [1]}, risks, [1])
    assert (result["minimum"], result["maximum"]) == tuple(gains[:2])
    assert result["opposite_signs"] and result["includes_zero"]
    assert ref.gain_range([(0, 1)], {0: [1]}, {}, [1]) is None
    assert ref.gain_range([(0, 1)], {0: [1]}, {0: [1], 1: [None]}, [1]) is None
    assert ref.survivors(4, {}) == (0, 1, 2, 3)
    # A fixed-width integer must be promoted before forming any product.
    two = np.array([[1, -(2**40)], [1, 2**40]], dtype=np.int64)
    huge = ref.moments(two, two[:, 1], np.array([1, 1], dtype=np.int64))
    assert huge[1][1] == 2**80 and ref.coefficients(huge, 1) == (0, Fraction(1, 2))
    same = {0: [0, 1], 1: [1, 0]}
    coupled = ref.gain_range([(k, k) for k in keep], same, same, [1, 1])
    assert coupled["minimum"] == coupled["maximum"] == 0
    # Reversing the checkpoint order cannot permit a different choice per checkpoint.
    shared = ref.gain_range([(0, k) for k in keep], {0: [1, 1]}, same, [1, 1])
    assert shared["minimum"] == shared["maximum"] == Fraction(1, 2)

    X, Y, W = [], [], []
    for delta, x, layer, head in product((-1, 1), (-1, 1), range(2), range(2)):
        n = 1 if x < 0 else 3
        X.extend([(1, layer, head, x)]*n)
        Y.extend([5+2*layer+3*head+2*x+delta]*n)
        W.extend([Fraction(1, 16*n)]*n)
    G = ref.moments(X, Y, W)
    assert G == ref.moments(2*X, 2*Y, [w/2 for w in 2*W])
    coef = ref.coefficients(G, 1, free=3)
    assert coef == (5, 2, 3, 1) and ref.risk(G, coef) == 2
    print("Validation gap", float(Fraction(w["paired_gaps"][0, 1])),
          "binary64 losses", w["binary64_mse"][:2], "exact choice", w["penalty"],
          "gain endpoints", list(map(float, gains[:2])))


def example_retuned_width():
    """A measured gain can remain after both extra columns disappear."""
    spec = DATA["width_regression"]
    expected = spec["penalty_change"]
    n, m, k = spec["split_sizes"]
    i = np.arange(n+m+k)
    z, s = 2*(i % 2)-1., 2*((i//2) % 2)-1.
    a = np.where(i<n, 1., np.where(i<n+m, .5, 0.))
    target = 4 + np.where(i<n, z+2*s, np.where(i<n+m, z-2*s, 0.))
    D, w = 4.25+.25*z, 5+.011*a*s
    h = np.sqrt(w*(w-D))
    r = np.sqrt((12-D**2/2-2*h**2/3)/2)
    assert np.all((0 < r) & (r < D/3) & (D < w) & (w < 1.5*D))
    rows = np.zeros((len(i),64,2))
    rows[:,0,0], rows[:,1,0] = D/2, -D/2
    rows[:,:2,1], rows[:,2,1] = -h[:,None]/3, 2*h/3
    rows[:,3,0], rows[:,4,0] = r, -r
    energy = np.sum(center_differences(rows)**2,axis=(1,2))
    check(energy, 12)
    check(D/2+np.linalg.norm(rows[:,0]-rows[:,2],axis=1), w)
    # The two coordinates embed isometrically in dimension 64.
    g = (D/2)**2/(1+np.exp(-D/2))+1.e-9
    key = np.eye(64)[0]
    basis = np.outer(key, key)
    mean = g[:n].mean()
    measured = np.array([score_rms(8*y*key/abs(value-mean), [key, -key],
                                   value*basis, mean*basis) for y, value in zip(target, g)])
    check(measured, target)
    target = measured
    D, w = D*1e-10, w*1e-10
    base = np.column_stack((0*i+128., energy*1e-20, np.sqrt(energy)*1e-10, D, 0.*i))
    for mul in spec["sensitivity_multipliers"]:
        for source in ("supplied", "svd"):
            diag = {}
            gain, drop, _ = compare(base, D, w, target, dict(spec, multiplier=mul),
                                    width_source=source, relative=False, diagnostics=diag)
            for name in ("width", "residual"):
                x = diag["comparison"][name]
                assert x["fit_kept"] and not x["refit_kept"] and drop[name]
                for phase in ("fit", "refit"):
                    np.testing.assert_allclose(diag[phase][name]["spread"], expected[phase+"_spread"],
                                               rtol=1e-11, atol=0)
                check(x["baseline_penalty"], expected["base_penalty"])
                check(x["penalty"], expected["extension_penalty"])
                check(x["tuned_mse"], expected["extension_mse"])
                check(x["shared_mse"], expected["base_mse"])
                check(gain[name], expected["tuned_gain"])
                assert x["shared_gain"] == expected["shared_gain"] == 0.
                check(x["penalty_gain"], gain[name])
    # Include all four transition types in a single weighted decomposition.
    records = [diag["comparison"]["width"]]
    for phase in ("fit", "refit"):
        assert diag[phase]["raw_residual"].shape == ((72,) if phase == "fit" else target.shape)
    for f, v, keep in [(0.,3.,(False,True)),(2.,2.,(True,True)),(0.,0.,(False,False))]:
        diag = {}
        x = 5.e-10+s*np.where(i<n,f,v)*1.e-12
        compare(base, D, x, target, spec, relative=False, diagnostics=diag)
        info = diag["comparison"]["width"]
        records.append(info)
        assert (info["fit_kept"],info["refit_kept"]) == keep
        if not keep[0]:
            assert info["penalty"] == info["baseline_penalty"]
        check(info["shared_gain"]+info["penalty_gain"],info["tuned_gain"])
    weights = [1., 2., 3., 4.]
    cases = inclusion_gains(records, weights)
    assert all(c["count"] == 1 for c in cases.values())
    check(cases[True,False]["penalty_gain"], expected["tuned_gain"]/10)
    for key in ("shared_gain", "penalty_gain", "tuned_gain"):
        check(sum(c[key] for c in cases.values()),
              np.average([r[key] for r in records],weights=weights))
    signed = [dict(records[0], shared_gain=0., tuned_gain=t, penalty_gain=t) for t in (-2., 1.)]
    check(inclusion_gains(signed)[True,False]["tuned_gain"], -.5)
    assert inclusion_gains(signed)[False,False]["count"] == 0
    for count in (1,2,5):
        q = np.array([2.,-1.])
        G = np.diag([1.,3.])
        K = np.arange(2*count,dtype=float).reshape(count,2)
        u,v,uv = operator_controls(G, np.zeros_like(G), q, K)
        y = score_rms(q, K, G, np.zeros_like(G))
        assert y <= uv+1e-14 and u==3. and (v==0.) == (count==1)
    print("Width omitted on refit: tuned gain",gain["width"],"common penalty gain 0.")


def example_width_regressions():
    """Exercise tuning, projection, column selection and refitting on both controls."""
    spec = DATA["width_regression"]
    seed, panels, size = spec["seed"], spec["replicates"], spec["directions"]
    if any(n % 2 for n in spec["split_sizes"]):
        raise AssertionError("Each control split must be balanced")
    state = np.arange(sum(spec["split_sizes"])) % 2  # distinct synthetic prompts
    for name in ("segments", "shape"):
        case = spec[name]
        if name == "segments":
            d, k = 3, 0
            t = DATA["matched_readout"]["t"]
            clouds = np.array([1 + np.outer([t, -t, 0], v)
                               for v in DATA["matched_readout"]["directions"]])
            exact = np.full(2, 2*t*sqrt(2))
        else:
            d, k = 4, 1
            e1, e2 = np.eye(d)[:2]
            clouds = np.array([[e1, v/2, -e1, -v/2] for v in (e1, e2)])
            exact = np.sqrt(DATA["width_controls"]["width_squared"])
        mean = clouds.mean(axis=1, keepdims=True)
        x = clouds - mean
        root = row_factor(clouds)
        check(root @ root, x @ x.swapaxes(-1, -2))
        # Change feature orientation and translate the rows, keeping labels fixed.
        rotation = np.linalg.qr(np.random.default_rng(seed).normal(size=(d, d)))[0]
        check(row_factor(clouds @ rotation + np.arange(d)), root)
        check(row_factor(np.ones((d, d))), 0.)
        if name == "segments":
            check(root[0], root[1])
        energy = exact_energies(clouds)
        diameter, left, right = diameter_pair(clouds)
        endpoints = diameter[state], left[state], right[state]
        # Length, energy, root energy, diameter, mean displacement, layer, head.
        base = np.array([[2, a, sqrt(a), b, 0, 1, 1] for a, b in zip(energy, diameter)])
        check(base[0], base[1])
        # Query sqrt(d)*e_k and keys +/-e_k observe just entry (k,k).
        # The published controls prescribe a collapsed input to the readout.
        check(mean[0], mean[1])
        native = synthetic_readout(clouds)
        reference = synthetic_readout(np.repeat(mean[0], d, axis=0))

        def outcomes(cache):
            key = np.eye(d)[k]
            return np.array([score_rms(sqrt(d)*key, [key, -key], g, cache) for g in native])

        y = outcomes(reference)
        check(y, case["targets"])
        check(np.var(y), case["baseline_mse"])
        balanced = outcomes(native.mean(axis=0))
        check(balanced, case["balanced_mean_targets"])
        contrast = abs(native[0, k, k] - native[1, k, k])
        for mass in (0., .25, .5, .75, 1.):
            pair = outcomes(mass*native[0] + (1-mass)*native[1])
            check(pair, [(1-mass)*contrast, mass*contrast])
            check(np.var(pair), ((1-2*mass)*contrast)**2/4)
        print(f"{name}: collapsed reference {y}, balanced native mean {balanced}.")

        def evaluate(w, source="supplied"):
            gains, omitted, residual = compare(base[state], diameter[state], w, y[state],
                                                spec, width_source=source)
            check(gains["duplicate"], 0.)
            check(gains["residual"], gains["width"])
            if omitted["width"] != omitted["residual"]:
                raise AssertionError("Residualization changed a constant-baseline contrast")
            return gains["width"], omitted["width"], residual

        gain, dropped, _ = evaluate(exact[state])
        check(round(gain, 4), case["exact_gain"])
        change, _, _ = compare(base[state], diameter[state], exact[state], y[state],
                               spec, relative=False)
        check(change["width"], gain*case["baseline_mse"]/100)
        # Use the exact common target to avoid manufacturing a contrast by rounding.
        constant = np.full(len(state), contrast/2)
        change, _, _ = compare(base[state], diameter[state], exact[state], constant,
                               spec, relative=False)
        check(change["width"], 0.)
        with np.testing.assert_raises_regex(ValueError, "positive baseline loss"):
            compare(base[state], diameter[state], exact[state], constant, spec)
        if dropped != (name == "segments"):
            raise AssertionError("Exact widths did not identify the control")
        # Each prompt has fresh directions, shared by the two estimators.
        rng = np.random.default_rng(seed)
        independent, adjusted = [], []
        for _ in range(panels):
            g = rng.standard_normal((len(state), size, d))
            raw, adj = paired_widths(root[state], g, endpoints)
            if np.any(adj < endpoints[0]):
                raise AssertionError("Adjusted width fell below the diameter")
            if name == "segments":
                check(adj, endpoints[0])
            independent.append(raw)
            adjusted.append(adj)

        def shared_panels(factor):
            rng = np.random.default_rng(seed)
            for _ in range(panels):
                yield projected_width(factor, rng.standard_normal((size, d)))[state]

        for mode, source, estimates in (("shared_direct", "direct", shared_panels(x)),
                                        ("shared_root", "svd", shared_panels(root)),
                                        ("independent_root", "svd", independent),
                                        ("adjusted", "adjusted", adjusted)):
            widths, results = [], []
            for w in estimates:
                widths.append([w[state == i].mean() for i in (0, 1)])
                results.append(evaluate(w, source))
            gains, dropped, residuals = map(np.asarray, zip(*results))
            check(round(gains.mean(), 4), case[mode])
            if name == "segments" and mode in ("shared_root", "adjusted"):
                check(gains, 0.)
                check(dropped.sum(), panels)
            else:
                check(dropped.sum(), 0)
            if name == "segments" and mode == "independent_root":
                np.testing.assert_equal(np.count_nonzero(gains > 0), case["independent_positive"])
            if name == "segments" and mode == "shared_direct":
                lam = min(spec["penalties"])
                check(gains, 100 * (1 - (lam/(1 + lam))**2))
                check(sum(a > b for a, b in widths), case["first_larger"])
            if name == "shape" and mode == "shared_root":
                check(np.round(np.mean(widths, axis=0), 4), case["mean_widths"])
            between, mc, net = residual_diagnostics(residuals)
            if mode in ("independent_root", "adjusted"):
                index = int(mode == "adjusted")
                check(round(mc, 5), case["panel_sd"][index])
                check(net, case["corrected_spread_sq"][index])
            print(f"{name}, {mode}: gain {gains.mean():.4f}%, dropped {dropped.sum()}/{panels}, "
                  f"residual spread {between:.5g}, panel variation {mc:.5g}, "
                  f"noise-corrected spread squared {net:.6g}.")

    # Nonconstant, dependent baseline columns. Held-out changes must not
    # affect the fitting design, even when a validation residual is large.
    diameter = np.arange(1., 9.)
    base = np.column_stack((diameter, 2*diameter, np.ones(8)))
    width = 3*diameter.copy()
    width[-2:] += 10.
    fit = slice(6)
    matrices, residual = designs(base, diameter, width, fit, spec["cutoff"])
    check(residual[fit], 0.)
    check(residual[-2:], 10.)
    check(matrices["residual"], matrices["base"])
    check(matrices["duplicate"][:, -1], matrices["base"][:, 0])
    # With a single standardized predictor, duplication halves its penalty.
    single = matrices["base"][:, :1]
    check(ridge_loss(single, diameter, fit, slice(6, None), .5),
          ridge_loss(matrices["base"], diameter, fit, slice(6, None), 1.))


def example_fit_precision():
    """Check the free intercept, resolved contrasts and redundant residuals."""
    spec = DATA["width_regression"]
    n, valid, test = spec["split_sizes"]
    i = np.arange(n+valid+test)
    y = i % 2
    a = 2.**14
    baseline = np.tile([2., a*a/2, a/sqrt(2), a, 0., 1., 1.], (len(i), 1))
    lam = min(spec["penalties"])
    expected = 100 * (1 - (lam/(1+lam))**2)
    # Use deliberately uncentered levels 0 and 2 to isolate the intercept.
    loss = ridge_loss((2*y)[:, None], y, slice(n), slice(n, n+valid), lam)
    np.testing.assert_allclose(loss, .25*(lam/(1+lam))**2, rtol=1e-12, atol=0)
    for multiplier in spec["sensitivity_multipliers"]:
        settings = dict(spec, multiplier=multiplier)
        for offset in (0., a):
            stats = {}
            gain, _, _ = compare(baseline, baseline[:, 3], offset + np.spacing(a)*y,
                                 y, settings, diagnostics=stats)
            check(gain["width"], expected)
            for stage in (stats["fit"], stats["refit"]):
                np.testing.assert_array_equal(stage["width"]["spread"], [2.**-39])
                np.testing.assert_array_equal(stage["width"]["omitted"], [False])
        for exponent in spec["duplicate_scale_exponents"]:
            v = (2.**exponent)*(1.e5+y)
            base = np.column_stack([np.full(len(i), 2), v**2/2, v/sqrt(2), v, 0.*v])
            stats = {}
            gain, _, residual = compare(base, v, v, y, settings, diagnostics=stats)
            for stage in (stats["fit"], stats["refit"]):
                if not stage["residual"]["omitted"][0] or stage["duplicate"]["omitted"][0]:
                    raise AssertionError("Only the projected duplicate should be omitted")
            if gain["residual"] != 0. or gain["duplicate"] <= 0.:
                raise AssertionError("Separate redundancy from the penalty change")
            check(gain["duplicate"], gain["width"])
            if multiplier == spec["multiplier"] and exponent in (0, 16):
                final = stats["refit"]
                print(f"Duplicate x 2^{exponent}: rank {final['projection_rank']}, "
                      f"spread {residual[:n+valid].std():.4g}, "
                      f"threshold {final['residual']['threshold'][0]:.4g}, "
                      f"residual gain {gain['residual']:.4f}%, duplicate {gain['duplicate']:.4f}%.")
        # Add a contrast orthogonal to both the intercept and the baseline.
        for size in (n, n+valid):
            fit = slice(size)
            v = 1.+y
            for exponent in (-40, -39):
                w = v + (2.**exponent)*(2*((i//2) % 2)-1)
                args = dict(fit=fit, cutoff=spec["cutoff"], multiplier=multiplier)
                design, raw = designs(v[:, None], v, w, **args)
                if design["residual"].shape[1] != (1 if exponent == -40 else 2):
                    raise AssertionError("A residual crossed the wrong side of the cutoff")
                other_v, other_w = v.copy(), w.copy()
                other_v[size:] -= 2.**15
                other_w[size:] += 2.**15
                changed, new_raw = designs(other_v[:, None], other_v, other_w, **args)
                np.testing.assert_array_equal(raw[fit], new_raw[fit])
                for name in design:
                    np.testing.assert_array_equal(design[name][fit], changed[name][fit])
    print(f"One-spacing contrast: gain {expected:.6f}% with and without the offset.")


def example_width_resolution():
    """Congruent segments must give zero gain on a shared row panel at every scale."""
    spec = DATA["width_regression"]
    control = spec["rescaling"]
    states = np.arange(sum(spec["split_sizes"])) % 4
    if any(n % 4 for n in spec["split_sizes"]):
        raise AssertionError("The four-state splits must be balanced")
    # A common translation can change the integer grid used on one record.
    toy = np.array([[0.], [2.], [3.]])
    if (labeled_distances(toy) != labeled_distances(toy+.125) or
            labeled_distances(toy) == labeled_distances(toy[::-1])):
        raise AssertionError("Exact distances must respect row labels and common shifts")
    changed = Counter()
    for d in control["widths"]:
        e = np.eye(d)
        u, v = e[0]-e[1], e[1]-e[2]
        panel = np.random.default_rng(control["seed"]).standard_normal((spec["directions"], d))
        query, keys = sqrt(d/2)*u, np.stack((e[0], -e[0]))
        for t in control["scales"]:
            a = np.array([1+t*np.outer(u, r) for r in (u, -u, v, -v)])
            x = center_differences(a)
            root = t*np.outer(u, u)
            if len({labeled_distances(record) for record in a}) != 1:
                raise AssertionError("Inconsistent labeled distance matrices")
            np.testing.assert_array_equal(x@x.swapaxes(1, 2), np.broadcast_to(root@root, x.shape))
            # Reuse a single analytic square root as a reference and also
            # evaluate each numerical factorization separately.
            ref = np.full(4, projected_width(root, panel))
            ends = diameter_pair(a)
            raw, adj = paired_widths(row_factor(a), panel, ends)
            np.testing.assert_allclose(raw, ref, rtol=1e-13, atol=0)
            np.testing.assert_allclose(adj, 2*sqrt(2)*t, rtol=1e-13, atol=0)
            energy = exact_energies(a)
            base = np.column_stack((energy, np.sqrt(energy), ends[0]))[states]
            np.testing.assert_array_equal(base, np.broadcast_to(base[0], base.shape))
            operators = synthetic_readout(1+(DATA["matched_readout"]["t"]/t)*(a-1))
            y = np.array([score_rms(query, keys, g, operators.mean(axis=0))
                          for g in operators])[states]
            check(np.var(y), DATA["four_state_mean"]["segments"]["baseline_mse"])
            for multiplier in spec["sensitivity_multipliers"]:
                settings = dict(spec, multiplier=multiplier)
                for source, values in (("svd", raw), ("adjusted", adj), ("supplied", ref)):
                    stats = {}
                    delta, _, residual = compare(base, base[:, 2], values[states], y, settings,
                                                 width_source=source, relative=False,
                                                 diagnostics=stats)
                    if any(delta.values()):
                        raise AssertionError("Congruent segments produced a gain")
                    for stage in ("fit", "refit"):
                        info = stats[stage]
                        for col in ("width", "residual"):
                            if not info[col]["omitted"][0]:
                                raise AssertionError("Unresolved column was retained")
                            if source == "svd" and multiplier == spec["multiplier"]:
                                changed[stage, col] += int(info[col]["resolution_changed"][0])
                    if source == "svd" and multiplier == spec["multiplier"]:
                        info = stats["fit"]
                        # Directly applying just the contrast screen diagnoses
                        # the platform-dependent effect of the extra floor.
                        before, _, unscreened = compare(base, base[:, 2], values[states], y,
                                                       settings, relative=False)
                        np.testing.assert_array_equal(residual, unscreened)
                        print(f"Shared panel d={d}, t={t}: spread {info['width']['spread'][0]:.5g}, "
                              f"floor {info['numerical_floor']:.5g}, "
                              f"MSE reduction {before['width']:.10g} before, {delta['width']} after.")
    print("Computed width decisions changed by the floor:", dict(changed))


def example_resolution_boundary():
    """Test the residual independently, including fitting and refit isolation."""
    spec = DATA["width_regression"]
    n, valid, test = spec["split_sizes"]
    i = np.arange(n+valid+test)
    b = i % 2
    pattern = 2*((i//2) % 2)-1
    for multiplier in spec["sensitivity_multipliers"]:
        for power in spec["residual_exponents"]:
            w = 2.**14 + b + 2.**power*pattern
            for count in (n, n+valid):
                fit = slice(count)
                args = dict(fit=fit, cutoff=spec["cutoff"], multiplier=multiplier)
                unfiltered, original = designs(b[:, None], b, w, **args)
                stats = {}
                mats, residual = designs(b[:, None], b, w, width_source="svd",
                                         diagnostics=stats, **args)
                np.testing.assert_array_equal(original, residual)
                if (mats["width"].shape[1] != 2 or mats["duplicate"].shape[1] != 2 or
                        unfiltered["residual"].shape[1] != 2):
                    raise AssertionError("A resolved contrast was lost")
                expected = 2.**power <= multiplier*2.**-52*np.max(w[fit])
                if (stats["residual"]["omitted"][0] != expected or
                        stats["residual"]["resolution_changed"][0] != expected):
                    raise AssertionError("Wrong decision near the residual floor")
                altered = w.copy()
                altered[count:] += 2.**28
                other, r = designs(b[:, None], b, altered, width_source="svd", **args)
                np.testing.assert_array_equal(r[fit], residual[fit])
                for name in mats:
                    np.testing.assert_array_equal(mats[name][fit], other[name][fit])
    w = 2.**14 + b
    w[n:n+valid] += 2.**16
    w[n+valid:] += 2.**18
    for source in ("svd", "adjusted", "supplied", "direct"):
        stats = {}
        compare(b[:, None], b, w, b, spec, width_source=source, diagnostics=stats)
        for stage, size in (("fit", n), ("refit", n+valid)):
            expected = (spec["multiplier"]*2.**-52*np.max(w[:size])
                        if source in ("svd", "adjusted") else 0.)
            if stats[stage]["numerical_floor"] != expected:
                raise AssertionError("Width resolution used the wrong source or fitting records")
    print("Residual boundary and fitting-set isolation passed.")


def example_response_origin():
    """Check small signed MSE changes without an absolute tolerance."""
    spec = DATA["width_regression"]
    n, valid, test = spec["split_sizes"]
    b = np.arange(n+valid+test) % 2
    base = np.ones((len(b), 1))
    lam = min(spec["penalties"])
    fraction = 1-(lam/(1+lam))**2
    for offset, spacing in spec["response_levels"]:
        y = offset+spacing*b
        for response in (y, y[::-1]):
            args = (base, base[:, 0], 2.+b, response, spec)
            delta, _, _ = compare(*args, relative=False)
            gain, _, _ = compare(*args)
            for name in ("width", "residual"):
                np.testing.assert_allclose(delta[name], spacing**2*fraction/4, rtol=1e-13, atol=0)
                np.testing.assert_allclose(gain[name], 100*fraction, rtol=1e-13, atol=0)
            if delta["duplicate"] != 0.:
                raise AssertionError("Constant duplicate changed the loss")
        print(f"Response offset {offset:g}, gap {spacing:g}: gain {gain['width']:.6f}%, "
              f"MSE reduction {delta['width']:.9g}.")
    constant = np.full(len(b), 2.**52)
    args = (base, base[:, 0], 2.+b, constant, spec)
    if any(compare(*args, relative=False)[0].values()):
        raise AssertionError("Constant response produced a gain")
    with np.testing.assert_raises(ValueError):
        compare(*args)
    constant[n:] += 1
    if ridge_loss(base, constant, slice(n), slice(n, None), lam) != 1.:
        raise AssertionError("A constant fitting response can have nonzero test loss")


def example_four_state_mean():
    """Use four equally weighted calibration states for a nonconstant mean-cache error."""
    settings = DATA["width_regression"]
    control = DATA["width_controls"]
    if any(n % 4 for n in settings["split_sizes"]):
        raise AssertionError("All three splits must contain complete groups of four")
    states = np.arange(sum(settings["split_sizes"])) % 4
    for family, d in (("segments", 3), ("shape", 4)):
        case = DATA["four_state_mean"][family]
        e = np.eye(d)
        if family == "segments":
            t = DATA["matched_readout"]["t"]
            v, w = np.array(DATA["matched_readout"]["directions"])
            clouds = np.array([1 + np.outer([t, -t, 0], u) for u in (v, -v, w, -w)])
            query, key = sqrt(d/2)*(e[0]-e[1]), e[0]
            exact = np.full(4, 2*t*sqrt(2))
            high, low = synthetic_readout(np.array([1+t, 1-t]))
            target = (high-low)/sqrt(2) * np.array([1, 1, 0, 0])
        else:
            clouds = np.array([[e[0], u/2, -e[0], -u/2] for u in (e[0], -e[0], e[1], -e[1])])
            query, key = sqrt(d/2)*(e[1]-e[3]), e[1]
            exact = np.repeat(np.sqrt(control["width_squared"]), 2)
            target = np.tanh(.25)/(4*sqrt(2)) * np.array([0, 0, 1, 1])

        # Calibrate before applying the common observation to each difference.
        operators = synthetic_readout(clouds)
        cache = operators.mean(axis=0)
        keys = np.stack([key, -key])
        check(score_rms(query, keys, cache, np.zeros_like(cache)), 0.)
        y = np.array([score_rms(query, keys, g, cache) for g in operators])
        check(y, target)
        check(np.var(y), case["baseline_mse"])
        x = center_differences(clouds)
        diameter = diameter_pair(clouds)[0]
        energy = exact_energies(clouds)
        base = np.column_stack((energy, np.sqrt(energy), diameter))
        check(base - base[0], 0.)
        check(clouds.mean(axis=1) - clouds[0].mean(axis=0), 0.)

        # Deliberately share one panel to expose sensitivity to orientation.
        panel = np.random.default_rng(control["seed"]).standard_normal((control["panel_size"], d))
        widths = {"exact": exact, "direct": projected_width(x, panel),
                  "root": projected_width(row_factor(clouds), panel)}
        sources = {"exact": "supplied", "direct": "direct", "root": "svd"}
        for kind, values in widths.items():
            changes, _, _ = compare(base[states], diameter[states], values[states], y[states],
                                    settings, relative=False, width_source=sources[kind])
            check(changes["duplicate"], 0.)
            percent = 100*changes["width"]/case["baseline_mse"]
            check(round(percent, 4), case["percent_reduction"][kind])
            print(f"Four-state mean, {family}, {kind}: MSE reduction {changes['width']:.9g} "
                  f"({percent:.4f}%).")

        # Independent Gaussian panels for every synthetic prompt and refit.
        # The same directions supply both width predictors. The states stay fixed.
        rng = np.random.default_rng(DATA["four_state_mean"]["panel_seed"])
        roots = row_factor(clouds)[states]
        endpoints = tuple(values[states] for values in diameter_pair(clouds))
        reductions = []
        for _ in range(settings["replicates"]):
            draws = rng.standard_normal((len(states), settings["directions"], d))
            raw, adj = paired_widths(roots, draws, endpoints)
            trial = []
            for source, values in (("svd", raw), ("adjusted", adj)):
                delta, _, _ = compare(base[states], diameter[states], values, y[states],
                                      settings, relative=False, width_source=source)
                check(delta["duplicate"], 0.)
                check(delta["residual"], delta["width"])
                trial.append(delta["width"])
            reductions.append(trial)
        mean = np.mean(reductions, axis=0)
        se = np.std(reductions, axis=0, ddof=1)/sqrt(len(reductions))
        check(mean, case["independent_mse"])
        check(se, case["independent_se"])
        print(f"Four-state mean, {family}, independent panels: "
              f"{mean[0]:.8g} (s.e. {se[0]:.6g}), adjusted {mean[1]:.8g} (s.e. {se[1]:.6g}).")


def example_coefficients(rng):
    # Build coefficients both from their defining sum and by regrouping wires.
    s, d, r = 4, 3, 2
    left, right = rng.normal(size=(2, d, r))
    operator = left @ right.T
    query, keys = rng.normal(size=(2, s, d))
    scores = query @ operator @ keys.T
    check(scores, (query @ left) @ (keys @ right).T)
    for causal in (False, True):
        pairs = [(i, j) for i in range(s) for j in range(s) if not causal or j <= i]
        token = np.zeros((s, s, len(pairs)))
        direct = np.zeros((s, d, s, d, len(pairs)))
        for out, (i, j) in enumerate(pairs):
            token[i, j, out] = 1
            direct[i, :, j, :, out] = operator
        regrouped = np.einsum("ijo,ab->iajbo", token, operator)
        check(direct, regrouped)
        check(np.einsum("iajbo,ia,jb->o", regrouped, query, keys),
              [scores[i, j] for i, j in pairs])
        # Recover an identity wire from the rank factorization.
        reduced = np.einsum("ua,iajbo,vb->iujvo", np.linalg.pinv(left),
                            direct, np.linalg.pinv(right))
        check(reduced, np.einsum("ijo,uv->iujvo", token, np.eye(r)))
        print(f"Score tensor: {len(pairs)} outputs, feature rank {r}, causal={causal}")


def example_dense_projection(rng):
    # Keep both feature legs in a single count class of binary words.
    s, copies = 2, 3
    n, f = s**copies, 2**copies
    keep = np.array([w.bit_count() == 1 for w in range(f)])
    padded = np.einsum("ac,bd,ij->aibjcd", np.eye(n), np.eye(n), np.diag(keep * 1.0))
    padded /= np.linalg.norm(padded)
    z = padded + rng.normal(size=padded.shape) / np.sqrt(padded.size)
    projected = z * keep[None, :, None, None, None, None]
    projected *= keep[None, None, None, :, None, None]
    check(np.vdot(projected, padded), np.vdot(z, padded))
    if np.linalg.norm(projected) > np.linalg.norm(z) or np.vdot(z, padded) <= 0:
        raise AssertionError("Dense feature projection failed")
    print("Feature masks preserve overlap and contract the norm.")


def example_rates():
    data = DATA["dense_scores"]
    for case in data["cases"]:
        diagonal = case["diagonal"] * case.get("repeat", 1)
        exact, rate = case["exact"], case["rate"]
        singular = np.linalg.svd(np.diag(diagonal), compute_uv=False)
        masses = singular[singular > 0] ** 2
        p = masses / masses.sum()
        entropy = -p @ np.log2(p)
        token_cost = 2 * log2(data["s"])
        check(token_cost + log2(len(p)), exact)
        check(token_cost + entropy, rate)
        print(f"Unit triangle: d={len(diagonal):2d}, exact {exact}, norm rate {rate:.6f}")

    window = DATA["frequency_window"]
    n = window["copies"]
    check(floor(n * (0.1 + n**(-0.25))), window["max_rare"])
    for spec in (window, window["narrow"]):
        k = spec["max_rare"]
        count = sum(comb(n, j) for j in range(k+1))
        # Sum the discarded mass as integers. Subtracting from a rounded
        # retained mass of one would erase the smaller of the two errors.
        discarded = sum(comb(n, j)*9**(n-j) for j in range(k+1, n+1))
        error = sqrt(discarded / 10**n)
        check(round(log2(count) / n, 6), spec["bits_per_copy"])
        np.testing.assert_allclose(error, spec["relative_error"], rtol=1e-12, atol=0.)
        if error > window["tolerance"]:
            raise AssertionError("Cutoff exceeds the requested relative norm tolerance")
        print(f"Cutoff {k} at {n} copies: {log2(count)/n:.6f} feature bits per copy, "
              f"relative error {error:.6g}.")

    # Project onto the high-information words before assigning summands
    # to sites. Here j >= k is the high-information event (inclusive).
    # At unit distances W = 3/2. Check the largest bound for one term.
    lower = window["lower"]
    bounds = []
    for k in range(n+1):
        tail = sum(comb(n, j)*9**(n-j) for j in range(k, n+1)) / 10**n
        slack = tail - window["tolerance"]**2
        if slack > 0:
            threshold = n*log2(10) - (n-k)*log2(9)
            bounds.append(((threshold + 1.5*log2(slack))/n, k, tail))
    bound, k, tail = max(bounds)
    check(k, lower["min_rare"])
    check(tail, lower["mass"])
    check(bound, lower["one_term"])
    for m, value in lower["more_terms"]:
        check(bound - 1.5*log2(m)/n, value)
    print(f"High-information tail from {k}: mass {tail:.8g}, one-term lower bound {bound:.6f}.")


def example_clipped_cost():
    """Clip a unit target and retain the minimum part of the boundary class."""
    window = DATA["frequency_window"]
    spec = window["clipped"]
    n, k = window["copies"], spec["boundary"]
    counts = [comb(n, j) for j in range(n+1)]
    weights = [9**(n-j) for j in range(n+1)]
    masses = [c*w for c, w in zip(counts, weights)]
    den, cap = 10**n, weights[k]
    if sum(masses) != den:
        raise AssertionError("The binomial masses must sum to one")
    # The error budget is exactly 1/100 in squared norm. Keep it rational
    # until logarithms, including the integer boundary on the last class.
    budget = den * Fraction(str(window["tolerance"]))**2
    clipped = sum(c*min(w, cap) for c, w in zip(counts, weights))
    if not budget < clipped <= den:
        raise AssertionError("Clipped mass must exceed the error budget")
    lower = (log2(den/cap) + 1.5*log2((clipped-budget)/den) - .5*log2(clipped/den))/n
    check(clipped/den, spec["mass"])
    check(lower, spec["lower"])
    discarded = sum(masses[k:])
    check(sqrt(discarded/den), spec["error_before"])
    take = ceil((discarded-budget)/cap)
    if not (0 < take <= counts[k] and discarded-take*cap <= budget < discarded-(take-1)*cap):
        raise AssertionError("One fewer word must miss the norm tolerance")
    upper = log2(sum(counts[:k])+take)/n
    check(take/counts[k], spec["class_fraction"])
    check(upper, spec["upper"])
    if not (window["lower"]["one_term"] < lower <= upper < window["narrow"]["bits_per_copy"]):
        raise AssertionError("Unexpected order of the finite score bounds")
    check(floor(lower*1e7)/1e7, .5785246)
    check(ceil(upper*1e7)/1e7, .5812971)
    # Use integer mass units to track the tiny surplus without cancellation.
    feature_count = sum(counts[:k]) + take
    retained = den - discarded + take*cap
    target = den - budget
    if feature_count != ceil((clipped-budget)/cap) or retained != den-clipped+feature_count*cap:
        raise AssertionError("Clipped mass and boundary-class count disagree")
    u = 128**n
    a = ceil(u*target/retained)
    if not (a < u and (a-1)*retained < u*target <= a*retained):
        raise AssertionError("Expected a strict reduction of the query-token dimension")
    saving = -log1p(-(u-a)/u)/(n*log(2))
    np.testing.assert_allclose(float((retained-target)/den), spec["surplus"], rtol=1e-12, atol=0.)
    np.testing.assert_allclose(saving, spec["token_saving"], rtol=1e-12, atol=0.)
    # Joint projection in the single-term case. Use exact mass units until
    # the last conversion to bits so that the endpoints remain distinguishable.
    excess, surplus = den-clipped, retained-target
    # Cross-multiply the stricter integer comparisons in Appendix A.
    scale = (feature_count-1)*cap**2
    margin = (clipped-budget)**2 - feature_count*scale
    if not (95*scale < 100*margin < 96*scale
            and 100*(excess-feature_count*cap) > 97*den
            and 0 < 1000*(feature_count+1)*surplus < den
            and 0 < target*u <= (u-1)*retained):
        raise AssertionError("The scalar tests do not force the integer feature dimension")
    if feature_count != spec["optimal_features"]:
        raise AssertionError("Unexpected optimal feature dimension")
    z_min = 1 - 2*surplus/(2*excess+feature_count*cap)
    z_max = Fraction(a, u)
    if not 0 < z_min < z_max < 1:
        raise AssertionError("Inconsistent one-term support and construction bounds")
    gap = log1p(float((z_max-z_min)/z_min))/(n*log(2))
    np.testing.assert_allclose(gap, spec["one_term_gap"], rtol=1e-12, atol=0.)
    with localcontext() as ctx:
        ctx.prec = 90
        rates = []
        for endpoint in (z_min, z_max):
            value = feature_count * endpoint
            rate = (Decimal(value.numerator)/Decimal(value.denominator)).ln()/Decimal(2).ln()/n
            rates.append(rate)
            if format(rate, ".17f") != spec["one_term_rate"]:
                raise AssertionError("Unexpected single-term cost above the token baseline")
        np.testing.assert_allclose(float(rates[1]-rates[0]), gap, rtol=1e-12, atol=0.)
    print(f"One-term optimum: {feature_count} features, {rates[0]:.17f} extra bits "
          f"per copy, interval width {gap:.6g}.")
    # On two symbols the variance is p(1-p) times the squared log odds.
    h = log2(10) - .9*log2(9)
    z = NormalDist().inv_cdf(1-window["tolerance"]**2)
    estimate = h + .3*log2(9)*z/sqrt(n)
    check(estimate, spec["normal_approximation"])
    print(f"Fixed tolerance: normal approximation {estimate:.7f}, "
          f"token saving {saving:.6g} bits per copy.")
    print(f"Clipped mass {clipped/den:.10f}, class {k} retained {100*take/counts[k]:.4f}%, "
          f"clipping and truncation bounds [{lower:.10f}, {upper:.10f}].")


def checked_fit(samples, *, rcond, anchor=None):
    """Report dense residual failures independently of the stored-cache loss."""
    cache, info = fit_logit_cache(samples, rcond=rcond, anchor=anchor, return_diagnostics=True)
    indices = info["sample_indices"]
    flags = info["unresolved_dense_residuals"]
    assert indices == [i for i, (w, *_) in enumerate(samples) if w > 0]
    scores = info["returned_cache_scores_squared"]
    losses = info["dense_weighted_losses"]
    assert len(scores) == len(indices) == len(losses)
    assert flags == [i for i, loss in zip(indices, losses) if loss is None]
    weighted = [Fraction(float(samples[i][0])) * score for i, score in zip(indices, scores)]
    for reference, loss in zip(weighted, losses):
        if loss is not None:
            assert abs(loss - reference) * 10**12 <= reference
    info["stored_loss"] = sum(weighted)
    print(f"Score fit rcond={rcond:g}, anchored={anchor is not None}, "
          f"sample_indices={indices}, unresolved_dense_residuals={flags}")
    return cache, info


def score_range_checks():
    """Compare exact pair sums and test both parities in each normal binade."""
    gen = Random(9082)

    def draw():
        signed = gen.choice((-1., 0., 1.)) * gen.uniform(.5, 1.)
        return ldexp(signed, gen.randint(-1072, 1023))

    for _ in range(320):
        d, k = gen.randint(1, 4), gen.randint(1, 6)
        q, keys, operator, cache = (np.array([[draw() for _ in range(d)] for _ in range(n)])
                                    for n in (1, k, d, d))
        square = score_squared(q[0], keys, operator, cache)
        q, keys, operator, cache = (np.vectorize(Fraction, otypes=[object])(a)
                                    for a in (q[0], keys, operator, cache))
        scores = q @ (operator-cache) @ keys.T
        total = sum(((x-y)**2 for x, y in combinations(scores, 2)), Fraction(0))
        assert square == total/(d*k*k)

    for exponent in range(-1022, 1024):
        first = ldexp(1., exponent)
        second = nextafter(first, inf)
        third = nextafter(second, inf)
        for lo, hi, even in ((first, second, first), (second, third, third)):
            midpoint = (Fraction(lo) + Fraction(hi))/2
            assert rounded_root(midpoint**2) == even
    print("320 extreme score cases and 4,092 midpoint tests passed.")


def example_exact_scores():
    """Contractions, centering, rounding and residuals at a stored cache."""
    score_range_checks()
    zero = np.zeros((2, 2))
    eye = np.eye(2)
    e, f = eye
    B = np.diag([1., 0.])
    q = 2.**-1022 * e
    K = np.array([e, -e]) * 2.**1023
    assert score_squared(q, K, B, zero) == 2
    np.testing.assert_allclose(operator_controls(B, zero, q, K), [1., sqrt(2), sqrt(2)],
                               rtol=2.e-15, atol=0.)
    np.testing.assert_array_equal(logit_design(q, K), [[1, 0, 0, 0], [-1, 0, 0, 0]])
    c, info = checked_fit([(1., q, K, B)], rcond=1.e-12)
    assert info["rank"] == 1 and np.max(abs(c - B)) < 1.e-14
    # Even operator subtraction can overflow before a contraction.
    assert score_squared(q, [e, -e], B*2.**1023, -B*2.**1023) == 8
    K = np.array([[2.**54, 2.**54], [1., -1.], [-1., 1.]])
    G = np.array([[1., -1.], [0., 0.]])
    for p in permutations(range(3)):
        keys = K[list(p)]
        assert score_squared(e, keys, G, zero) == Fraction(4, 3)
        c, info = checked_fit([(1., e, keys, G)], rcond=1.e-12)
        assert info["rank"] == 1
        stored = score_squared(e, keys, G, c)
        assert info["returned_cache_scores_squared"] == [stored]
        assert abs(stored / Fraction(4, 3) - 1) < Fraction(1, 10**12)
    assert score_squared(e, K, G, G) == score_squared(e, K[:1], G, zero) == 0
    assert score_squared(e, np.repeat(K[:1], 4, axis=0), G, zero) == 0
    assert score_rms(0*e, K, G, zero) == 0
    K = np.array([e, -e])
    for j in (-600, 600):
        r = score_squared(e*2.**j, K, B, zero)
        assert r == Fraction(2)**(2*j - 1)
        assert rounded_root(r) == sqrt(.5)*2.**j
    # A common scale can represent a fit even when the original design
    # itself cannot be materialized in the supported binary64 range.
    for j in (-600, 600):
        q, keys = e*2.**j, K*2.**j
        assert score_squared(q, keys, B, zero) == Fraction(2)**(4*j - 1)
        for evaluate in (lambda: score_rms(q, keys, B, zero), lambda: logit_design(q, keys)):
            with np.testing.assert_raises(FloatingPointError):
                evaluate()
        c, info = checked_fit([(1., q, keys, B)], rcond=1.e-12)
        check(c, B)
        assert info["exponent"] == 2*j and info["singular_values"] is None
        assert info["smallest_kept"] > 0 and info["largest_discarded"] == 0
    for v in (sys.float_info.min, 1., sys.float_info.max):
        assert rounded_root(Fraction(v)**2) == v
    for v in (Fraction(2)**-1023, Fraction(2)**1024):
        with np.testing.assert_raises(FloatingPointError):
            rounded_root(v*v)
    for keys, cache in (([], B), (K, zero + np.nan), (K[:, :1], B)):
        with np.testing.assert_raises(ValueError):
            score_squared(e, keys, B, cache)
    for weight, cutoff in ((0., .1), (-1., .1), (np.nan, .1), (1., 0.), (1., 1.)):
        with np.testing.assert_raises(ValueError):
            fit_logit_cache([(weight, e, K, eye)], rcond=cutoff)
    with np.testing.assert_raises(FloatingPointError):
        fit_logit_cache([(1., [2.**700, 2.**-700], K, eye)], rcond=1.e-10)

    # The correction of one is lost on adding back the anchor. Test the
    # mismatch with zero, the surviving weighted loss and source indexing.
    anchor = 2.**54 * B
    calls = [(.75, e, K, anchor), (0., f, K, eye), (.25, e, K, anchor + 4*B)]
    c, info = checked_fit(calls, rcond=1.e-12, anchor=anchor)
    assert c[0, 0] == anchor[0, 0]
    assert info["sample_indices"] == info["unresolved_dense_residuals"] == [0, 2]
    assert info["dense_weighted_losses"] == [None, None]
    assert info["returned_cache_scores_squared"] == [0, 8]
    assert info["stored_loss"] == 2
    print("Final addition at 2^54, stored squared scores 0 and 8, weighted loss", info["stored_loss"])

    rng = np.random.default_rng(318)
    for _ in range(100):
        d, k = map(int, rng.integers(2, 6, size=2))
        q, K, G, c = (rng.normal(size=shape) for shape in (d, (k, d), (d, d), (d, d)))
        # Independent pair formula, contracting the key differences first.
        u, A, H, C = (np.vectorize(Fraction, otypes=[object])(a) for a in (q, K, G, c))
        pair = sum((u @ (H - C) @ (a - b))**2 for a, b in combinations(A, 2))/(d*k*k)
        assert score_squared(q, K, G, c) == pair
        dense = np.linalg.norm(logit_design(q, K) @ (G-c).ravel(order="F"))**2
        assert abs(Fraction(dense)-pair)*10**12 <= pair
    print("Exact scores, six key orders, rounding, stored cache and 100 pair checks passed.")


def example_unbalanced_prompts():
    """Equal prompt mass, free indicator coefficients and paired prompt draws."""
    weights = prompt_weights([1, 3])
    rows, targets, mass = [], [], []
    for shift, j, layer, head in product((-1, 1), range(4), range(2), range(2)):
        x = -1 if j == 0 else 1
        rows.append([1, layer, head, x])
        targets.append(5 + 2*layer + 3*head + 2*x + shift)
        mass.append(weights[j]/8)
    X, y, w = map(np.asarray, (rows, targets, mass))

    def solve(X, y, w):
        r = np.sqrt(w)
        design = np.vstack((X*r[:, None], [0, 0, 0, 1]))
        return np.linalg.lstsq(design, np.r_[y*r, 0.], rcond=1.e-12)[0]

    fit = solve(X, y, w)
    check(fit, [5., 2., 3., 1.])
    check(w @ (y - X @ fit)**2, 2.)
    check([w.sum(), w @ X[:, 3], w @ X[:, 3]**2], [1., 0., 1.])
    copies = np.where(X[:, 3] > 0, 2, 1)
    idx = np.repeat(np.arange(len(w)), copies)
    check(solve(X[idx], y[idx], (w/copies)[idx]), fit)
    assert abs(solve(X, y, np.ones(len(w))/len(w))[0] - fit[0]) > .1
    gain = np.array([[1., 3.], [5., 7.]])
    whole = [gain[list(ix)].mean() for ix in product((0, 1), repeat=2)]
    np.testing.assert_equal(whole, [2., 4., 4., 6.])
    print("Unbalanced prompt fit", fit, "MSE", w @ (y-X@fit)**2, "paired draws", whole)


def example_calibration_order():
    """A paired raw failure precedes any cache-dependent precision decision."""
    H = np.diag([1., 0.])
    raw = [[(0*H, 0*H)], [(2*H, 2*H)]*3, [(6*H, None), (6*H, 6*H)]]

    def valid(g):
        return (g is not None and g.shape == H.shape and np.isfinite(g).all()
                and np.max(abs(g)) <= np.finfo(np.float64).max)

    def fit(multiplicity):
        mask = [[valid(g) for prefix in source for g in prefix] for source in raw]
        keep = [all(flags) for flags in mask]
        assert sum(flags.count(False) for flags in mask) == 1
        assert sum(sum(flags) for ok, flags in zip(keep, mask) if not ok) == 3
        mass = sum(m for ok, m in zip(keep, multiplicity) if ok)
        if not mass:
            return None
        # Binary64 input values, exact rational reference, one storage rounding.
        records = [(Fraction(m, mass*len(source)), pair)
                   for ok, source, m in zip(keep, raw, multiplicity) if ok for pair in source]
        assert sum(w for w, pair in records) == 1
        mean = np.zeros((2, 2, 2))
        for k, i, j in np.ndindex(mean.shape):
            exact = sum(w*Fraction(float(pair[k][i, j])) for w, pair in records)
            mean[k, i, j] = float(exact)
        return mean

    mean = fit([1, 1, 1])
    np.testing.assert_array_equal(mean, [H, H])
    np.testing.assert_array_equal(fit([1, 3, 0]), [1.5*H, 1.5*H])
    assert fit([0, 0, 3]) is None
    assert score_rms([1., 0.], [[1., 0.]], H, 0*H) == 0
    for tol in (1.e-12, 1.e-13):
        # Only required dependencies propagate a failed check. Never refit.
        def available(required, solver, diagnostic):
            passed = {key: abs(y-x) <= tol*x for key, (x, y) in
                      zip(("mean", "score", "extra"), (required, solver, diagnostic))}
            return passed["mean"], passed["score"], passed["mean"] and passed["score"]

        ok, failure = (1., 1.+2.**-46), (0., 2.**-46)
        assert available(ok, ok, failure) == (True, True, True)
        assert available(ok, failure, ok) == (True, False, False)
        assert available(failure, ok, ok) == (False, True, False)
    np.testing.assert_array_equal(mean, [H, H])
    print("Raw pairing, prompt mass, storage rounding and fit withholding verified.")


def example_recalibration():
    """Recompute eligibility on all assessment sources after a cache draw."""
    operators = np.array([np.zeros((2, 2)), np.diag([2., 0.])])
    query = np.array([1., 0.])
    keys = np.stack([query, -query])

    def screen(calibration_ids, delta, tolerance):
        cache = operators[calibration_ids].mean(axis=0)
        reference = np.array([score_rms(query, keys, g, cache) for g in operators])
        # Two records per source. Inject one known discrepancy in each pair.
        measured = reference[:, None] + np.array([delta, 0.])
        failed = abs(measured-reference[:, None]) > tolerance*reference[:, None]
        keep = ~failed.any(axis=1)
        paired = ~keep[:, None] & ~failed
        return keep, int(failed.sum()), int(paired.sum())

    def paired_average(mask, multiplicity):
        w = np.asarray(multiplicity)*mask
        return None if not w.any() else np.average([1., 3.], weights=w)

    for tol in (1.e-12, 1.e-13):
        first, second = [screen([j, j], 2.**-46, tol) for j in range(2)]
        assert first[1:] == second[1:] == (1, 1)
        np.testing.assert_array_equal(first[0], [False, True])
        np.testing.assert_array_equal(second[0], [True, False])
        assert paired_average(first[0], [1, 1]) == 3
        assert paired_average(second[0], [1, 1]) == 1
        assert paired_average(second[0], [0, 2]) is None
    primary, strict = [screen([0, 0], 2.**-40, tol) for tol in (1.e-12, 1.e-13)]
    assert primary[0].sum() == 1 and strict[0].sum() == 0
    assert paired_average(primary[0] & strict[0], [1, 1]) is None
    print("Recalibration swaps retained prompts and preserves paired exclusions.")


def example_anchor_precision():
    keys = np.array([[1., 0.], [-1., 0.]])
    scenario = DATA["anchor_precision"]
    for powers in scenario["powers_of_two_a_t_h"]:
        a, t, h = (2.**power for power in powers)
        anchor = np.diag([a, 0.])
        calls = [(.5, np.array([1., t if j > 0 else 0.]), keys,
                  anchor + np.array([[0., 0.], [j*h, 0.]])) for j in (1, -1)]
        cache, info = checked_fit(calls, anchor=anchor, rcond=scenario["relative_cutoff"])
        np.testing.assert_equal(info["rank"], 2)
        np.testing.assert_allclose(cache[1, 0], h, rtol=2.e-14, atol=0.)
        assessment = score_rms([0., 1.], keys, calls[0][3], cache)
        check(assessment, abs(h-cache[1, 0])/sqrt(2))
        print(f"Anchored correction a={a:g}, t={t:g}, h={h:g}, "
              f"assessment RMS={assessment:g}, unresolved blocks={info['unresolved_dense_residuals']}")
    for bad in (np.ones(2), np.eye(3), np.zeros((1, 2)), np.diag([np.inf, 0.]),
                np.diag([0., np.nan])):
        with np.testing.assert_raises(ValueError):
            fit_logit_cache(calls, anchor=bad, rcond=1.e-13)


def example_permuted_energy():
    spec = DATA["width_regression"]
    control = DATA["permutation_control"]
    d = control["head_width"]
    e = np.eye(d)
    u = e[0]-e[1]
    r = np.full(d, 2.**control["small_coordinate_exponent"])
    r[0] = control["large_coordinate"]
    records = np.array([1+np.outer(u, v) for v in (r, -r, r[::-1], -r[::-1])])
    exact = exact_energies(records)
    np.testing.assert_array_equal(exact, np.full(4, 32768+control["reference_offset_in_ulps"]*2.**-37))
    if len({labeled_distances(a) for a in records}) != 1:
        raise AssertionError("Distances changed under a feature permutation")
    native = np.sum(center_differences(records)**2, axis=(1, 2))
    diameter = diameter_pair(records)[0]
    panel = np.random.default_rng(control["panel_seed"]).standard_normal((control["panel_size"], d))
    w = projected_width(row_factor(records), panel)
    query, keys = sqrt(d/2)*u, np.stack([e[0], -e[0]])
    operators = synthetic_readout(1+(.4/128)*(records-1))
    states = np.arange(sum(spec["split_sizes"])) % 4
    y = np.array([score_rms(query, keys, g, operators.mean(axis=0))
                  for g in operators])[states]
    # The native reduction is platform dependent. Force a one-spacing
    # contrast too, independent of BLAS or array layout.
    stress = 32768 + np.array(control["native_offsets_in_ulps"])*2.**-37
    for m in spec["sensitivity_multipliers"]:
        settings = dict(spec, multiplier=m)
        for energy in (exact, native, stress):
            base = np.column_stack([energy, np.sqrt(energy), diameter])[states]
            info = {}
            gains, _, _ = compare(base, diameter[states], w[states], y, settings,
                                  width_source="svd", relative=False, diagnostics=info)
            if any(gains.values()) or any(not z["base"]["omitted"].all() for z in (info["fit"], info["refit"])):
                raise AssertionError("Numerical contrast survived in a congruent control")
        # Use the perturbed energy as a duplicate to exercise its own floor.
        v = stress[states]
        b = np.column_stack([v, v])
        stats = {}
        mats, _ = designs(b, v, w[states], slice(48), spec["cutoff"], multiplier=m,
                          diagnostics=stats, base_computed=[True, False])
        np.testing.assert_array_equal(stats["base"]["omitted"], [True, False])
        np.testing.assert_array_equal(mats["duplicate"], mats["base"])
        fitted, _ = designs(b, v, w[states], slice(48), spec["cutoff"], multiplier=m,
                            base_computed=False, diameter_computed=False)
        if fitted["duplicate"].shape[1] != 3:
            raise AssertionError("Externally resolved contrasts were lost")
        losses = [ridge_loss(fitted["base"][:, :1], y, slice(72), slice(72, None), p)
                  for p in spec["penalties"]]
        check(min(losses), control["mse_with_artificial_contrast"])
        check(np.var(y), control["mse_resolved"])
    print("Permuted energy offsets in ulps:", (native-32768)*2.**37,
          "rounded reference:", (exact-32768)*2.**37)


def example_logit_cache():
    # One prefix from prompt A, three from B. Each prompt has half the mass.
    weights = prompt_weights([1, 3])
    check(weights, [.5, 1/6, 1/6, 1/6])
    check(prompt_weights([2, 2]), np.full(4, .25))
    for bad in ([], [2, 0], [-1], [1.5], [[1, 2]]):
        with np.testing.assert_raises(ValueError):
            prompt_weights(bad)
    identity = np.eye(2)
    e1, e2 = identity
    keys1, keys2 = np.array([e1, -e1]), np.array([e2, -e2])
    operators = np.array([np.zeros((2, 2)), identity, identity, identity])
    check(np.average(operators, axis=0, weights=weights), identity/2)
    check(operators.mean(axis=0), .75*identity)
    calls = [(w, e1, keys1, g) for w, g in zip(weights, operators)]
    check(checked_fit(calls, rcond=1e-12)[0], np.diag([.5, 0.]))

    # A calibration nullspace direction becomes visible on assessment.
    call = (.5, e1, keys1, identity)
    cache, _ = checked_fit([call], rcond=1e-12)
    check(cache, np.diag([1., 0.]))
    check(checked_fit([call], rcond=1e-12, anchor=identity)[0], identity)
    for q, keys, expected in ((e1, keys1, 0.), (e2, keys2, 1/sqrt(2))):
        check(score_rms(q, keys, identity, cache), expected)
    # Move that direction just above zero. The cutoff now changes the fitted operator.
    calls = [call, (.5, 1e-6*e2, keys2, identity)]
    for cutoff, rank, expected in ((1e-5, 1, cache), (1e-8, 2, identity)):
        c, info = checked_fit(calls, rcond=cutoff)
        check(c, expected)
        check(info["singular_values"], [.5, 5e-7, 0., 0.])
        np.testing.assert_equal(info["rank"], rank)
        np.testing.assert_equal(info["rcond"], cutoff)
        assert info["smallest_kept"] > cutoff*info["scaled_spectrum"][0]
        assert info["largest_discarded"] <= cutoff*info["scaled_spectrum"][0]

    # An anchored solve keeps the anchor, even along a nonzero singular
    # direction discarded by the cutoff. The other coordinate is refitted.
    check(checked_fit(calls, rcond=1e-5, anchor=np.diag([0., 7.]))[0], np.diag([1., 7.]))
    check(checked_fit(calls, rcond=1e-8, anchor=np.diag([0., 7.]))[0], identity)

    # Only entry (0,0) is visible. The second observation has four times
    # the key scatter and twice the weight. The third has singleton support.
    samples = [
        (.25, [1, 0], [[1, 0], [-1, 0]], [[1, 5], [8, 2]]),
        (.50, [1, 0], [[2, 0], [-2, 0]], [[3, 9], [8, 4]]),
        (.25, [1, 0], [[9, 0]], [[17, 1], [13, 7]]),
    ]
    check(checked_fit(samples, rcond=1e-12)[0], [[25/9, 0], [0, 0]])
    check(checked_fit(samples[-1:], rcond=1e-12)[0], np.zeros((2, 2)))
    check(checked_fit(samples[-1:], rcond=1e-12, anchor=identity)[0], identity)
    rng = np.random.default_rng(DATA["seed"])
    for d, count in ((3, 2), (3, 16), (6, 30)):
        gram = np.zeros((d*d, d*d))
        rhs = np.zeros(d*d)
        samples = []
        for i in range(count):
            k = 1+i%7
            q, keys, g = (rng.normal(size=shape) for shape in (d, (k, d), (d, d)))
            design = logit_design(q, keys)
            centering = np.eye(k)-1/k
            h = np.kron(keys.T@centering@keys, np.outer(q, q))/(d*k)
            check(design.T@design, h)
            check(design@g.ravel(order="F"), (q@g@keys.T@centering)/sqrt(d*k))
            w = (i+1)/(count*(count+1)/2)
            gram += w*h
            rhs += w*(h@g.ravel(order="F"))
            samples.append((w, q, keys, g))
        c, _ = checked_fit(samples, rcond=1e-12)
        check(gram@c.ravel(order="F"), rhs)

        def risk(cache):
            return float(sum(Fraction(w) * score_squared(q, keys, g, cache)
                             for w, q, keys, g in samples))

        mean = sum(w*g for w, _, _, g in samples)
        nearest, _ = checked_fit(samples, rcond=1e-12, anchor=mean)
        check(risk(nearest), risk(c))
        # The correction lies in the nullspace and is perpendicular to the
        # displacement from the mean to the closest least-squares solution.
        check(gram @ (nearest-c).ravel(order="F"), 0.)
        check(np.linalg.norm(c-mean)**2,
              np.linalg.norm(c-nearest)**2 + np.linalg.norm(nearest-mean)**2)
        if risk(c) > risk(mean) + 1e-11:
            raise AssertionError("Calibration loss exceeded that of the weighted mean")
    print("Centered logit fits passed for full rank, deficient rank and singleton support.")


def example_risk(rng):
    operators = rng.normal(size=(4, 3, 3))
    weights = np.array(DATA["cache_weights"])
    cache = operators[0]
    mean = np.einsum("i,iab->ab", weights, operators)
    risk = weights @ np.sum((operators - cache) ** 2, axis=(1, 2))
    dist2 = np.sum((operators[:, None] - operators[None, :]) ** 2, axis=(2, 3))
    scatter = np.triu(np.outer(weights, weights) * dist2).sum()
    check(risk, scatter + np.sum((mean - cache) ** 2))
    print(f"Cache: weighted risk {risk:.6f}, scatter {scatter:.6f}")


if __name__ == "__main__":
    rng = np.random.default_rng(DATA["seed"])
    example_gain_boundary(rng)
    example_row_image()
    example_rounded_gram()
    example_underflow()
    example_centering_order()
    example_forward_order()
    example_forward_overflow()
    example_forward_offset()
    example_square_underflow()
    example_joint_feasibility()
    example_metric_input(rng)
    example_fixed_length(rng)
    example_inverse_limits()
    example_gain_stretch()
    example_stability()
    example_polarization(rng)
    example_one_sided_spanning()
    example_finite_wires()
    example_corner_certificate()
    example_ordinary_certificate()
    example_attention()
    example_head_bound(rng)
    example_selected_head()
    example_matched_readout()
    example_rows()
    example_common_rows()
    example_population_bounds()
    example_row_diagnostics()
    example_scaled_pairs()
    example_width_controls()
    example_adjusted_width()
    example_exact_diameter()
    example_storage_floor()
    example_width_regressions()
    example_penalty_precision()
    example_retuned_width()
    example_operator_scales()
    example_column_units()
    example_fit_precision()
    example_width_resolution()
    example_resolution_boundary()
    example_response_origin()
    example_four_state_mean()
    example_coefficients(rng)
    example_dense_projection(rng)
    example_rates()
    example_clipped_cost()
    example_risk(rng)
    example_logit_cache()
    example_exact_scores()
    example_unbalanced_prompts()
    example_calibration_order()
    example_recalibration()
    example_anchor_precision()
    example_permuted_energy()
    print("All synthetic checks passed.")
