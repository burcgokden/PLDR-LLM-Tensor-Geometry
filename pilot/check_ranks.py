"""Certify ranks and nearby directions from the binary64 data in Appendix D.5.

Run in pilot/ with NumPy only. The default path checks the identified input
bytes. Use --compare to compare with a fresh fit from the validation archives.
"""
import argparse
from hashlib import sha256
from fractions import Fraction
from itertools import combinations
from math import isqrt

import numpy as np

from exact_fit import fit_within, integerize

STACK = "4eb375f2258436cacbe772d96aba806e0b9526794a8e05623677cad78a8a5ca4"
TOL = Fraction(1, 5 * 10**14)
ROW_PRIME, COLUMN_PRIME = 1_000_003, 65_521


def determinant_mod(X, b):
    """Rational determinant of X/b reduced modulo the row prime."""
    p = ROW_PRIME
    assert X.shape == (len(X), len(X)) and b % p
    A = (X % p).astype(np.int64)
    det = pow(b, -len(A), p)
    for k in range(len(A)):
        rows = np.flatnonzero(A[k:, k])
        if not len(rows):
            return 0
        i = k + rows[0]
        if i != k:
            A[[i, k]] = A[[k, i]]
            det = -det
        pivot = int(A[k, k])
        det = det * pivot % p
        ratios = A[k+1:, k] * pow(pivot, -1, p) % p
        # Reduce before each product. Each signed update has magnitude < p^2.
        A[k+1:, k:] = (A[k+1:, k:] - ratios[:, None] * A[k, k:]) % p
    return det


def invertible_by_columns(X):
    """Independently reduce the integer numerator to the identity by columns."""
    p = COLUMN_PRIME
    A = (X % p).astype(np.int64)
    for k in range(len(A)):
        columns = np.flatnonzero(A[k, k:])
        if not len(columns):
            return False
        j = k + columns[-1]
        A[:, [j, k]] = A[:, [k, j]]
        A[:, k] = A[:, k] * pow(int(A[k, k]), -1, p) % p
        coeff = A[k].copy()
        coeff[k] = 0
        A = (A - A[:, k, None] * coeff[None, :]) % p
    return np.array_equal(A, np.eye(len(A), dtype=np.int64))


def full_rank(X, b):
    residue = determinant_mod(X, b)
    assert residue != 0 and b % COLUMN_PRIME and invertible_by_columns(X)
    return residue


def minor(X, i, j):
    return X[i, i]*X[j, j] - X[i, j]*X[j, i]


def columns(X):
    # combinations supplies the lexicographically first pair in case of a tie.
    pair = max(combinations(range(len(X)), 2), key=lambda ij: abs(minor(X, *ij)))
    assert minor(X, *pair) != 0
    return pair, X[:, pair]


def adjugate(M):
    return np.array([[M[1, 1], -M[0, 1]], [-M[1, 0], M[0, 0]]], dtype=object)


def centered_core(Y):
    """Interpolate a principal block, then correct its symmetric core."""
    pair, U = columns(Y)
    B = adjugate(Y[np.ix_(pair, pair)])
    h = U.sum(axis=0)
    K = B if h @ h == 0 else (h @ h)**2 * B - (h @ B @ h)*np.outer(h, h)
    assert minor(K, 0, 1) != 0
    return pair, U @ K @ U.T


def plane_projection(X, Y):
    """Project sym(X) on the column plane of X, keeping integer numerators."""
    pair, U = columns(X)
    G = U.T @ U
    assert minor(G, 0, 1) > 0
    V = U @ adjugate(G)
    # For g=det(G) and P the orthogonal projector, B=g^2 P Y P and w=g P 1.
    B = V @ (U.T @ Y @ U) @ V.T
    w = V @ U.sum(axis=0)
    L = B if w @ w == 0 else (w @ w)**2 * B - (w @ B @ w)*np.outer(w, w)
    return pair, L


def verify_direction(W):
    assert W.shape == (64, 64)
    X, b = integerize(W)
    Y = X + X.T
    raw = full_rank(X, b)
    projected = full_rank(4096*Y - Y.sum(), 8192*b)
    for pair, L in (centered_core(Y), plane_projection(X, Y)):
        # Both constructions factor through two columns by definition.
        assert np.array_equal(L, L.T) and L.sum() == 0 and minor(L, *pair) != 0
        assert fit_within(W, L, TOL)
    return raw, projected


def verify_blocks(blocks):
    """Joint signed distance for an unrestricted block-diagonal competitor."""
    assert blocks.shape == (2, 64, 64)
    X, b = integerize(blocks)
    A, B = X
    assert np.array_equal(A, A.T) and np.array_equal(B, B.T)
    full_rank(A, b)
    full_rank(B, b)
    pair, U = columns(A)
    k = max(range(len(B)), key=lambda j: abs(B[j, j]))
    # Clear one common denominator including its sign to preserve relative scale.
    first = B[k, k] * (U @ adjugate(A[np.ix_(pair, pair)]) @ U.T)
    second = minor(A, *pair) * np.outer(B[:, k], B[:, k])
    assert minor(first, *pair) != 0 and second[k, k] != 0
    assert fit_within(blocks, np.stack([first, second]), TOL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", help="require byte-identical fitted directions")
    args = parser.parse_args()
    for p in (ROW_PRIME, COLUMN_PRIME):
        assert p**2 < 2**63 and all(p % j for j in range(2, isqrt(p)+1))
    data = np.load("directions64.npy", allow_pickle=False)
    assert data.shape == (5, 14, 64, 64) and data.dtype == np.dtype("<f8")
    assert sha256(data.tobytes(order="C")).hexdigest() == STACK
    if args.compare:
        from directions import directions
        fitted = np.stack([directions(m)[0][1] for m in range(1, 6)]).astype("<f8")
        if fitted.tobytes() != data.tobytes():
            raise ValueError("Fitted bytes differ. Check the eigensolver and BLAS environment.")
        print("Validation reconstruction matched", STACK)
    for W in data.reshape(-1, 64, 64):
        verify_direction(W)
    print("70 primary directions and their exact projections have rank 64.")
    print("Both centered rank-two constructions pass the strict signed distance test at", TOL)
    with np.load("certificate/fits.npz") as fits:
        assert np.array_equal(data[2, 0], fits["w64"])
        for key, residues in (("w59", (257087, 945154)), ("w64", (492413, 321085))):
            assert verify_direction(fits[key]) == residues
            print(key, "raw and projected determinants modulo", ROW_PRIME, residues)
    with np.load("witnesses3.npz") as archive:
        np.testing.assert_array_equal(archive["order"], [5, 8])
        assert archive["blocks"].shape == (2, 2, 64, 64)
        for blocks in archive["blocks"]:
            verify_blocks(blocks)
    print("Both offset competitors have nearby exact rank-three representatives.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for all certificate checks.")
    main()
