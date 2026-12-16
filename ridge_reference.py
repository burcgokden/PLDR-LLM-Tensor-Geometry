"""Exact penalty selection on retained, unstandardized regression inputs.

Rows of X start with an intercept and any independent unpenalized indicators.
Inputs are binary64 or rational. No assessment data enter select().
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from numbers import Integral


def rational(value):
    """Ensure both rational components have arbitrary precision, even for NumPy integers."""
    if isinstance(value, Integral):
        return Fraction(int(value))
    q = Fraction(value)
    return Fraction(int(q.numerator), int(q.denominator))


def moments(X, y, weights=None):
    """Normalized Gram matrix for [X, y], compressing repeated rows."""
    rows = Counter()
    if weights is None:
        weights = [1]*len(y)
    for x, target, w in zip(X, y, weights, strict=True):
        if x[0] != 1 or w <= 0:
            raise ValueError("Expected a unit intercept and positive weights")
        rows[(*x, target)] += rational(w)
    if not rows:
        raise ValueError("Expected a nonempty split")
    n = len(next(iter(rows)))
    G = [[0]*n for _ in range(n)]
    for row, weight in rows.items():
        if len(row) != n:
            raise ValueError("Expected a rectangular design")
        values = tuple(map(rational, row))
        for i, u in enumerate(values):
            for j in range(i, n):
                G[i][j] += weight*u*values[j]
    total = G[0][0]
    for i in range(n):
        for j in range(i, n):
            G[i][j] = G[j][i] = G[i][j]/total
    return G


def coefficients(G, penalty, free=1):
    """Solve the variance-penalized normal equations in original units."""
    A = [row.copy() for row in G[:-1]]
    n = len(A)
    if not 1 <= free <= n or penalty <= 0:
        raise ValueError("Check the unpenalized block and positive penalty")
    penalty = rational(penalty)
    for j in range(free, n):
        variance = G[j][j]-G[0][j]**2
        if variance <= 0:
            raise ValueError("Drop constant continuous columns before fitting")
        A[j][j] += penalty*variance
    for j in range(n):
        pivot = A[j][j]
        if pivot <= 0:
            raise ValueError("Dependent unpenalized columns")
        A[j] = [a/pivot for a in A[j]]
        for k in range(n):
            if k != j:
                A[k] = [a-A[k][j]*b for a, b in zip(A[k], A[j])]
    return tuple(row[-1] for row in A)


def paired_gap(G, b, c):
    """Evaluate E[(r_b-r_c)(r_b+r_c)] by exact bilinear contraction."""
    if len(G) != len(b)+1 or len(c) != len(b):
        raise ValueError("Inconsistent coefficient count")
    # Both residuals use the same coefficient −1 for y. Their difference
    # has zero final coefficient and their sum has final coefficient −2.
    return sum((u-v)*g*(s+t) for u, v, row in zip(b, c, G)
               for s, t, g in zip((*b, -1), (*c, -1), row))


def risk(G, b):
    return G[-1][-1]+paired_gap(G, b, (0,)*len(b))


def survivors(size, lower):
    """Only a certified strictly positive lower bound rejects candidate j."""
    keep = tuple(j for j in range(size)
                 if all(lower.get((j, k), 0) <= 0 for k in range(size) if j != k))
    if not keep:
        raise ValueError("Inconsistent bounds")
    return keep


def select(fit, validation, grid, free=1):
    """Return the first proved minimizer, exact losses and signed pair gaps."""
    fits = [coefficients(fit, p, free) for p in grid]
    losses = tuple(risk(validation, b) for b in fits)
    gaps = {}
    for i, j in combinations(range(len(fits)), 2):
        d = paired_gap(validation, fits[i], fits[j])
        assert d == losses[i]-losses[j]
        gaps[i, j], gaps[j, i] = d, -d
    return survivors(len(grid), gaps)[0], losses, gaps


def gain_range(pairs, baseline, extension, weights):
    """Evaluate a frozen list of admissible index pairs on common checkpoints.

    Each risk dictionary maps a penalty index to per-checkpoint risks.
    Pass diagonal pairs for identical tuning designs. Include every baseline
    choice in extension for the common-penalty comparison. Missing risk
    vectors return None. No choice is made using these risks.
    """
    w = tuple(map(rational, weights))
    if not w or min(w) <= 0:
        raise ValueError("Expected positive weights")
    def average(values):
        return sum(q*rational(x) for q, x in zip(w, values, strict=True))/sum(w)
    rows = {}
    for u, v in pairs:
        if any(data.get(k) is None or any(x is None for x in data[k]) for data, k in
               ((baseline, u), (extension, u), (extension, v))):
            return None
        a, b, c = average(baseline[u]), average(extension[u]), average(extension[v])
        rows[u, v] = dict(tuned=a-c, shared=a-b, retuning=b-c)
    if not rows:
        raise ValueError("No admissible pairs")
    gains = [row["tuned"] for row in rows.values()]
    lo, hi = min(gains), max(gains)
    return dict(pairs=rows, minimum=lo, maximum=hi, opposite_signs=lo < 0 < hi,
                includes_zero=lo <= 0 <= hi)
