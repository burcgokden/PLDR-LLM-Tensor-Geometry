"""Input coefficients and finite tests for common article panels, using NumPy only."""
from fractions import Fraction

import numpy as np


# Original order, head (both one-based), corpus article, original and new target.
# These replacements were selected after examining the test responses.
REPLACEMENTS = ((5, 13, 12, 1258, 1154), (8, 5, 5, 3325, 3080))


def replacement_indices(positions, case):
    order, _, article, old, new = case
    [(j, a)] = np.argwhere((positions == (article, new)).all(axis=-1))
    assert tuple(positions[order-1, a]) == (article, old) and order != j+1
    idx = np.full(positions.shape[1], order-1)
    idx[a] = j
    return idx, a


def rank_three(axis):
    """Return both diagonal blocks, before projection for evaluation."""
    theta, U = np.linalg.eigh(axis)
    i, j = np.argsort(-abs(theta))[:2]
    a, b = theta[i], theta[j]
    first = a * np.outer(U[:, i], U[:, i])
    second = b * np.outer(U[:, j], U[:, j])
    blocks = np.stack([first+second, first]) / np.sqrt(2*a*a+b*b)
    np.testing.assert_array_equal(np.linalg.matrix_rank(blocks, tol=1.e-11), [2, 1])
    return blocks


def action(blocks):
    """Reexpress the energy numerator against the single-copy denominator."""
    x = blocks.sum(0) / np.sqrt(2.)
    return x - x.mean()


def minimum_ratio(numerator, energy, competitor=None):
    """Minimize a ratio over one order per article. Input shape (orders, articles).

    Scale binary64 values to integers *before* any subtraction. At each step
    the ratio decreases strictly unless the sum of column minima is zero.
    There are finitely many panels, all with positive denominator.
    """
    def units(values):
        if values.shape != energy.shape or not np.isfinite(values).all():
            raise ValueError("Expected conforming finite arrays")
        # 2^-1074 is a common unit, including for subnormal inputs.
        def convert(v):
            n, d = float(v).as_integer_ratio()
            return n << (1075-d.bit_length())
        return np.array([convert(v) for v in values.flat], object).reshape(values.shape)

    if energy.ndim != 2 or not energy.size or (energy <= 0).any():
        raise ValueError("Every stored call needs positive total energy")
    n, e = units(numerator), units(energy)
    if competitor is not None:
        n -= units(competitor)
    a = np.arange(e.shape[1])
    chosen = np.zeros_like(a)
    while True:
        p, q = n[chosen, a].sum(), e[chosen, a].sum()
        gaps = q*n - p*e
        best = gaps.argmin(axis=0)
        residual = gaps[best, a].sum()
        if residual == 0:
            return Fraction(p, q), best
        assert residual < 0
        chosen = best
