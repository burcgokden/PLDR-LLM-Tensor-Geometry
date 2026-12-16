"""Small centered attention-score controls on stored binary64 arrays.

Use score_squared for the exact rational outcome and score_rms for its
normal-range binary64 value. Dense least squares is a separate diagnostic.
"""
from fractions import Fraction
from math import isfinite, isqrt, ldexp
import sys

import numpy as np


def _rat(x):
    return Fraction.from_float(float(x))


def _query_keys(query, keys):
    q, K = np.asarray(query, dtype=float), np.asarray(keys, dtype=float)
    if (not q.size or q.ndim != 1 or K.ndim != 2 or not len(K) or K.shape[1] != q.size
            or not np.isfinite(q).all() or not np.isfinite(K).all()):
        raise ValueError("Expected a finite query and nonempty allowed keys of the same width")
    return q, K


def _inputs(query, keys, operator, cache):
    q, K = _query_keys(query, keys)
    G, c = np.asarray(operator, dtype=float), np.asarray(cache, dtype=float)
    if (G.shape != (q.size, q.size) or c.shape != G.shape
            or not np.isfinite(G).all() or not np.isfinite(c).all()):
        raise ValueError("Expected finite square operators matching the query width")
    return q, K, G, c


def _scores(q, K, G, c):
    # Difference and contract before any rounding or key centering.
    active = [(i, _rat(v)) for i, v in enumerate(q) if v]
    z = [sum((v * (_rat(g[i]) - _rat(b[i])) for i, v in active), Fraction())
         for g, b in zip(G.T, c.T)]
    return [sum(_rat(k) * u for k, u in zip(row, z)) for row in K]


def score_squared(query, keys, operator, cache):
    """Exact squared RMS, including zero, even outside the range of a float."""
    q, K, G, c = _inputs(query, keys, operator, cache)
    s = _scores(q, K, G, c)
    k, total = len(s), sum(s)
    return sum((k * t - total)**2 for t in s) / (q.size * k**3)


def _log_floor(r):
    b = r.numerator.bit_length() - r.denominator.bit_length()
    return b - int(r < Fraction(2)**b)


def rounded_root(r):
    """Square root of a rational, rounded once to nearest with ties to even."""
    if r == 0:
        return 0.
    if not _rat(sys.float_info.min)**2 <= r <= _rat(sys.float_info.max)**2:
        raise FloatingPointError("RMS outside the supported normal range")
    exponent = _log_floor(r) // 2 - 52
    scaled = r / Fraction(2)**(2 * exponent)
    a, b = scaled.numerator, scaled.denominator
    j = isqrt(a // b)
    # Compare with the squared midpoint between consecutive significands.
    diff = 4 * a - b * (2 * j + 1)**2
    return ldexp(j + int(diff > 0 or (diff == 0 and j % 2)), exponent)


def score_rms(query, keys, operator, cache):
    return rounded_root(score_squared(query, keys, operator, cache))


def _rows(q, K, weight, scores=None):
    """Signed squared magnitudes in column order, with optional right side."""
    k = len(K)
    means = [sum(map(_rat, col)) / k for col in K.T]
    if scores is not None:
        avg = sum(scores) / k
    factor = _rat(weight) / (q.size * k)
    for j, key in enumerate(K):
        row = [(_rat(x) - m) * _rat(y) for x, m in zip(key, means) for y in q]
        if scores is not None:
            row.append(scores[j] - avg)
        yield [x * abs(x) * factor for x in row]


def _dense(rows, scale_squared):
    def cast(x):
        y = rounded_root(abs(x) / scale_squared)
        return -y if x < 0 else y
    return np.array([[cast(x) for x in row] for row in rows])


def logit_design(query, keys):
    """Unscaled design for vectorization checks. Its rounded product can cancel."""
    q, K = _query_keys(query, keys)
    return _dense(_rows(q, K, 1.), 1)


def fit_logit_cache(samples, *, rcond, return_diagnostics=False, anchor=None):
    """Truncated least squares for small (weight, query, keys, operator) samples.

    The zero anchor selects minimum norm. A supplied anchor is retained on
    discarded directions. With diagnostics, inspect unresolved_dense_residuals
    before using any solver residual. Exact scores refer to the stored cache.
    """
    if not 0 < rcond < 1:
        raise ValueError("Expected a relative cutoff strictly between zero and one")
    rows, blocks = [], []
    g = anchor
    for index, (weight, query, keys, operator) in enumerate(samples):
        if g is None:
            g = np.zeros_like(operator, dtype=float)
        q, K, G, g = _inputs(query, keys, operator, g)
        weight = float(weight)
        if not isfinite(weight) or weight < 0:
            raise ValueError("Expected nonnegative finite weights")
        if weight:
            start = len(rows)
            rows.extend(_rows(q, K, weight, _scores(q, K, G, g)))
            blocks.append((index, slice(start, len(rows)), weight, q, K, G))
    if not blocks:
        raise ValueError("Calibration needs positive total weight")

    # A single scale for [D | b] preserves the relative weights of all calls.
    peak = max(abs(x) for row in rows for x in row)
    exponent = 1 + _log_floor(peak) // 2 if peak else 0
    scale_squared = Fraction(2)**(2 * exponent)
    aug = _dense(rows, scale_squared)
    D, b = aug[:, :-1], aug[:, -1]
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        x, _, rank, sv = np.linalg.lstsq(D, b, rcond=rcond)
        cache = g + x.reshape(g.shape, order="F")
        residual = b - D @ x
    if not all(np.isfinite(a).all() for a in (cache, sv, residual, x)):
        raise FloatingPointError("Nonfinite least-squares result")

    flags, exact, losses = [], [], []
    for index, sl, weight, q, K, G in blocks:
        score = score_squared(q, K, G, cache)
        exact.append(score)
        reference = _rat(weight) * score
        loss = sum(_rat(z)**2 for z in residual[sl]) * scale_squared
        if abs(loss - reference) * 10**12 > reference:
            flags.append(index)
            losses.append(None)
        else:
            losses.append(loss)
    if not return_diagnostics:
        return cache
    # The scaled spectrum and exponent remain available if restoration fails.
    with np.errstate(over="ignore", under="ignore"):
        original = np.ldexp(sv, exponent)
    if not np.isfinite(original).all() or np.any((sv != 0) & (original == 0)):
        original = None
    return cache, dict(rank=rank, rcond=rcond, exponent=exponent, scaled_spectrum=sv,
                       smallest_kept=sv[rank-1] if rank else None,
                       largest_discarded=sv[rank] if rank < len(sv) else None,
                       singular_values=original, unresolved_dense_residuals=flags,
                       sample_indices=[block[0] for block in blocks],
                       dense_weighted_losses=losses, returned_cache_scores_squared=exact)
