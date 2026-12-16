"""Finite checks for the causal prefix inequality and outward rounding."""
from math import comb, factorial
from fractions import Fraction as Q
from itertools import product


def check_increments():
    # g_j = y_j squared makes x_j = g_j to the power 3/2 integral.
    for k in range(101):
        for j in range(k + 1):
            assert factorial(2 * k + 1) >= comb(k, j) * factorial(2 * j + 1) * factorial(2 * (k - j) + 1)
    assert Q(factorial(5), comb(2, 1) * factorial(3)**2) == Q(5, 3)
    count = 0
    for m in range(2, 8):
        M = m * (m + 1) // 2
        for y in product(range(4), repeat=m):
            x = [a ** 3 for a in y]
            S, T = sum(a * a for a in y), sum(x)
            # B is the weighted sum for the preceding prefix.
            B = sum((m - i - 1) * a for i, a in enumerate(x))
            Z = sum((m - 1 - 2 * i) * a for i, a in enumerate(x))
            assert Z == 2 * B - (m - 1) * T
            step = Q((B + T) ** 2, M) - Q(B * B, M - m)
            assert step == Q(T * T, m) - Q(Z * Z, m * (m * m - 1))
            assert step >= Q(S ** 3, m * m)
            assert (step == Q(S ** 3, m * m)) == (len(set(y)) == 1)
            count += 1
    assert count == 21840
    print("Exact checks of the increment and equality case", count)


def bounds(v, K=16):
    """Bound ln(v) for 1 <= v <= 2 by the atanh series with a geometric tail."""
    z = Q(v - 1, v + 1)
    assert 0 <= z <= Q(1, 3)
    lo = 2 * sum(z ** k / k for k in range(1, 2 * K, 2))
    tail = 2 * z ** (2 * K + 1) / ((2 * K + 1) * (1 - z * z))
    return lo, lo + tail


LN2_LOW, LN2_HIGH = bounds(2)


def log2(n):
    k = n.bit_length() - 1
    x, y = bounds(Q(n, 2 ** k))
    return k + x / LN2_HIGH, k + y / LN2_LOW


def check_rates():
    n = 128
    M = n * (n + 1) // 2
    ml, mh = log2(M)
    edges = [log2(i) for i in range(1, n + 1)]
    # For an entropy lower bound, subtract the upper weighted log sum.
    hl = ml - sum(i * v for i, (_, v) in enumerate(edges, 1)) / M
    hh = mh - sum(i * u for i, (u, _) in enumerate(edges, 1)) / M
    xl = log2(10)[0] - 9 * log2(9)[1] / 10
    xh = log2(10)[1] - 9 * log2(9)[0] / 10
    lower = (xl + hl + ml / 2, xh + hh + mh / 2)
    upper = (xl + 2 * hl, xh + 2 * hh)
    assert Q('13.70147') < lower[0] < lower[1] < Q('13.70148')
    assert Q('13.92273') < upper[0] < upper[1] < Q('13.92274')
    print('R minus, R plus', float(lower[0]), float(upper[1]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_increments()
    check_rates()
