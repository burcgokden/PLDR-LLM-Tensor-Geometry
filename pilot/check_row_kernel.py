"""Small exact controls for the fixed-row verifier. Run from pilot/ after compilation."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from fractions import Fraction as Q

import numpy as np

from certify_rows import caps, cover, fit_within, negative, prod, ranktwo


def rejects(fn, *args):
    try:
        fn(*args)
    except AssertionError:
        return
    raise RuntimeError(f"Unexpected acceptance by {fn.__name__}")


def check_gram(rng):
    for width in (1, 3, 64, 65, 4096):
        X = rng.integers(-(2**25)+1, 2**25, (17, width), dtype=np.int64)
        X[0] = 2**25-1
        X[1] = -(2**25-1)
        # Object entries force arbitrary-precision integer products and sums.
        np.testing.assert_array_equal(prod(X), X.astype(object) @ X.T.astype(object))
    rejects(prod, np.full((2, 3), 2**25, np.int64))
    rejects(prod, np.full((2, 3), -(2**63), np.int64))
    rejects(prod, np.zeros((1, 4097), np.int64))


def check_inertia(rng):
    # Congruence preserves inertia and the unit lower triangular factor
    # makes every leading minor nonzero. Vary the number of negative signs.
    for i in range(1, 16):
        X = np.tril(rng.integers(-250, 250, (i, i))).astype(object)
        np.fill_diagonal(X, 1)
        for j in range(i+1):
            diag = np.diag([-1]*j+[1]*(i-j)).astype(object)
            assert negative(X @ diag @ X.T) == j
    rejects(negative, np.array([[0, 1], [1, 0]], dtype=object))


def check_distance():
    W = np.array([0.5, 0.])
    L = np.array([1, 0], dtype=object)
    assert not fit_within(W, L, Q(1, 2))  # Strict inequality at the threshold.
    assert fit_within(W, -L, Q(3, 5))
    assert not fit_within(W, L, Q(2, 5))
    rejects(fit_within, W, 0*L, Q(1, 2))
    rejects(fit_within, W.astype(np.float32), L, Q(1, 2))
    rejects(fit_within, np.array([np.nan, 0.]), L, Q(1, 2))
    for n, k, power in [(58, 30397792106, 70), (64, 29596806401, 74)]:
        with np.load("certificate/fits.npz") as z:
            W = z["w59" if n == 58 else "w64"]
        with np.load(f"certificate/witness{n}.npz") as z:
            B, T = z["B"].astype(object), np.diag(z["t"]).astype(object)
        h = B.sum(0)
        L = B @ (T*(h@h)**2 - (h@T@h)*np.outer(h, h)) @ B.T
        assert max(float(x).as_integer_ratio()[1] for x in W.flat) == 2**power
        assert not fit_within(W, L, Q(k, 10**19))
        assert fit_within(W, L, Q(k+1, 10**19))
        assert fit_within(-W, L, Q(31, 10**10))
        assert not fit_within(2*W, L, Q(31, 10**10))
        print(n, "distance times 10^19 in", (k, k+1), "(upper endpoint excluded)")


def check_witnesses():
    with np.load("certificate/witness58.npz") as data:
        H, u, B, t = (data[key] for key in ("H", "u", "B", "t"))
    D = 3044152980428887
    rejects(caps, H, D, np.ones(6, dtype=np.int64))
    H[1, 0] += 1
    rejects(caps, H, D, u)
    rejects(ranktwo, None, D, None, np.zeros_like(B), t)

    # With unit caps all six summands can go to a single list, with sum 3.
    assert cover([Q(1)]*6, Q(1), Q(1), Q(7)) == 6
    # With zero caps the minimum squared norm of s is 6/4 at equal halves.
    assert cover([Q(0)]*6, Q(0), Q(1), Q(1)) == Q(3, 4)


if __name__ == "__main__":
    rng = np.random.default_rng(24)
    check_gram(rng)
    check_inertia(rng)
    check_distance()
    check_witnesses()
    print("Exact Gram, inertia, fit proximity, rejection and support bound checks passed.")
