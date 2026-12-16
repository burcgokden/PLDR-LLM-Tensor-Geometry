"""Dyadic decoding and the strict signed distance test in Appendix D.5."""
from fractions import Fraction as Q

import numpy as np


def integerize(values):
    """Represent a finite binary64 array exactly as X/b using Python integers."""
    assert values.dtype == np.float64 and values.size and np.isfinite(values).all()
    pairs = [float(w).as_integer_ratio() for w in values.flat]
    b = max(q for _, q in pairs)
    X = np.array([p*(b//q) for p, q in pairs], dtype=object)
    return X.reshape(values.shape), b


def fit_within(W, L, tol):
    """Strict Frobenius bound up to sign against the normalized integer L.

    A common denominator is enough because the binary64 ratios are dyadic.
    All subsequent products and sums use unbounded Python integers.
    """
    assert W.shape == L.shape and W.dtype == np.float64 and np.isfinite(W).all()
    assert isinstance(tol, Q) and 0 < tol < 1
    u, v = tol.numerator, tol.denominator
    X, b = integerize(W)
    X = X.ravel()
    assert all(isinstance(x, (int, np.integer)) for x in L.flat)
    coeff = list(map(int, L.flat))
    A = sum(x*x for x in X)
    S = sum(y*y for y in coeff)
    P = sum(x*y for x, y in zip(X, coeff, strict=True))
    H = v*v*A + (v*v-u*u)*b*b
    assert S > 0 and H > 0
    return (2*b*P*v*v)**2 > S*H*H
