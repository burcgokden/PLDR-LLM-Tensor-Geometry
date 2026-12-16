"""Verify the two fixed-array bounds of Appendix D.5 with integer witnesses.

Run in pilot/ with assertions enabled. Only --propose needs SciPy.
The binary64 arrays are inputs. Proximity up to sign is checked exactly.
"""
import argparse
import ctypes as ct
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import math
from pathlib import Path

import numpy as np

from exact_fit import fit_within

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")

DIGEST = {
    "F": "14543118cf7b5d1320f53038cd842328d77de611a4eb46f356d38dfb216f2c7a",
    58: "5de7ca0ce4610687c77d26867c6521cf30a1dbc737adf4ed2ee061a106bfe3a4",
    64: "c3b823bf799d29311222d03d3b1f89fa11a3b69592ed13360ef522fba93ebfaa",
}
# a0, b0, proposal scale in ten-thousandths, subdivision target in thousandths.
PARAMS = {58: (2448, 3145, 1017, 506), 64: (2614, 3189, 886, 513)}
gram = ct.CDLL(str(Path("row_gram.so").resolve())).gram
gram.argtypes = [ct.c_int, ct.c_int, ct.c_void_p, ct.c_void_p]
gram.restype = None


def small(X):
    assert X.dtype == np.int64 and X.min() > -(2**25) and X.max() < 2**25


def prod(X):
    # Every partial sum is bounded in magnitude by 4096 * 2^50.
    small(X)
    assert X.ndim == 2 and max(X.shape) <= 4096
    X = np.ascontiguousarray(X, dtype=np.int32)
    Y = np.empty((len(X), len(X)), dtype=np.int64)
    gram(*X.shape, X.ctypes.data, Y.ctypes.data)
    return Y


def negative(A):
    """Count negative pivots by signs of successive leading determinants."""
    d, count = 1, 0
    for k in range(len(A)):
        p = A[k, k]
        assert p != 0
        count += int(d*p < 0)
        v = A[k+1:, k, None]
        V = A[k+1:, k+1:]
        numerator = p*V - v*v.T
        assert (numerator % d == 0).all()
        V[:] = numerator // d
        d = p
    return count


def caps(H, D, bounds):
    assert H.shape == (64, 64) and np.array_equal(H, H.T)
    small(H)
    assert bounds.dtype == np.int64 and bounds.shape == (6,)
    assert np.all(bounds > 0) and np.all(bounds[:-1] >= bounds[1:])
    out = []
    for i, u in enumerate(map(int, bounds)):
        diag = u*np.eye(len(H), dtype=object)
        assert negative(diag-H) + negative(diag+H) <= i
        out.append(Q(u, math.isqrt(D)))
    return out


def cover(z, a, b, goal):
    """Bound the symmetric bilinear polarization on each closed simplex."""
    leaves = []

    def image(x, word):
        s = x + [1-t for t in x[::-1]]
        q, idx = [Q(0), Q(0)], [0, 0]
        for k, c in zip(s, word):
            q[c] += k*z[idx[c]]
            idx[c] += 1
        return s, q

    def dot(u, v):
        return sum(x*y for x, y in zip(u, v))

    def test(cell, word, depth):
        V = [image(v, word) for v in cell]
        bound = max((3*b+(a-b)*dot(s, t)+dot(q, r))/2
                    for s, q in V for t, r in V)
        if bound < goal:
            leaves.append((bound, depth))
            return
        assert depth < 9
        _, i, j = max((sum((x-y)**2 for x, y in zip(p, q)), i, j)
                      for i, p in enumerate(cell) for j, q in enumerate(cell) if i != j)
        mid = [(x+y)/2 for x, y in zip(cell[i], cell[j])]
        for k in (i, j):
            test(cell[:k]+[mid]+cell[k+1:], word, depth+1)

    vertices = [[Q(1)]*j+[Q(1, 2)]*(3-j) for j in range(4)]
    for word in product([0, 1], repeat=5):
        test(vertices, (0,)+word, 0)
    print("cells, depth, cap", len(leaves), max(d for x, d in leaves), float(max(leaves)[0]))
    return max(leaves)[0]


def ranktwo(A, D, W, B, t):
    assert B.dtype == t.dtype == np.int64 and B.shape == (64, 2) and t.shape == (2,)
    B, T = B.astype(object), np.diag(t).astype(object)
    h = B.sum(0)
    C = T*(h@h)**2 - (h@T@h)*np.outer(h, h)
    L = B@C@B.T
    assert L.sum() == 0 and C[0, 0]*C[1, 1] != C[0, 1]**2
    R = B.T@B
    assert R[0, 0]*R[1, 1] > R[0, 1]**2
    tol = Q(31, 10**10)
    assert fit_within(W, L, tol), "integer direction fails the fit distance bound"
    print("exact fit distance up to sign <", tol)
    w, en = L.flatten(), 0
    for block in np.array_split(A, 16):
        y = block.astype(object)@w
        en += y@y
    return Q(int(en), int(D*(w@w)))


def shifts(M, H, D, a, b):
    # Entries of M are at most D by Cauchy-Schwarz, H entries below 2^25.
    small(H)
    for i, x in enumerate((a, b)):
        Y = M.copy() if i else np.outer(H.ravel(), H.ravel())-M
        Y.flat[::4097] += x*D//10000
        assert np.max(abs(Y)) < 3*D
        yield Y


def propose(folder, n, M, D, W):
    """Save floating-point proposals as integers for separate verification."""
    from scipy.sparse.linalg import eigsh
    a, b, c, _ = PARAMS[n]
    l, V = np.linalg.eigh(W)
    i = abs(l).argsort()[-2:]
    B = np.rint(2**30*V[:, i]).astype(np.int64)
    t = np.rint(2**30*l[i]).astype(np.int64)
    _, V = eigsh(M/D, k=1, which="LA", tol=1e-12, v0=np.sin(np.arange(4096)+.5))
    V = V.reshape(64, 64)
    H = np.rint((V+V.T)*.5*math.sqrt(D*c/10000)).astype(np.int64)
    u = np.ceil(np.linalg.svd(H, compute_uv=False)[:6]).astype(np.int64)+1
    np.savez_compressed(folder / f"witness{n}.npz", B=B, t=t, H=H, u=u)
    for side, Y in enumerate(shifts(M, H, D, a, b)):
        L = np.rint(np.linalg.cholesky(Y.astype(float))).astype(np.int64)
        small(L)
        np.savez_compressed(folder / f"factor{n}_{side}.npz",
                            lower=L[np.tril_indices(4096)].astype(np.int32))


def run(folder, n, F, generate):
    with np.load(folder / "fits.npz") as f:
        W = f["w59" if n == 58 else "w64"]
    F = F[:64*n].reshape(64*n, -1)
    scaled = np.ldexp(F, 60)  # exact binary scaling on these finite inputs
    assert np.max(np.abs(scaled)) < 2**25
    A = np.rint(scaled).astype(np.int64)
    small(A)
    assert sha256(A.astype("<i4").tobytes()).hexdigest() == DIGEST[n]
    D = sum(int(row@row) for row in A)
    assert 2**50 <= D <= 2**52
    z2 = sum(int(x)**2 for x in A.sum(1))
    err = Q(A.size, 4)+Q(z2, 4096)
    assert 4*err*6000**2 < D
    print(n, "energy", D, "norm perturbation", math.sqrt(4*float(err)/D))
    M = prod(A.T).reshape((64,)*4).transpose(0, 2, 1, 3).reshape(4096, 4096)
    assert np.array_equal(M, M.T)
    if generate:
        propose(folder, n, M, D, W)
    with np.load(folder / f"witness{n}.npz") as data:
        low = ranktwo(A, D, W, data["B"], data["t"])
        H = data["H"]
        z = caps(H, D, data["u"])
    print("rank-two gain", float(low), "singular caps", list(map(float, z)))
    a, b, _, goal = PARAMS[n]
    for side, Y in enumerate(shifts(M, H, D, a, b)):
        L = np.zeros((4096, 4096), dtype=np.int64)
        with np.load(folder / f"factor{n}_{side}.npz") as data:
            v = data["lower"]
            assert v.dtype == np.int32 and v.shape == (4096*4097//2,)
            L[np.tril_indices(4096)] = v
        E = Y-prod(L)
        assert np.max(abs(E)) < 2**48
        radius = int(abs(E).sum(1).max())
        assert 10**7*radius < 120*D  # tighter than the 1/10000 slack
        print("residual", side, radius/D)
    upper = cover(z, Q(a+1, 10000), Q(b+1, 10000), Q(goal, 1000))
    delta = Q(1, 3000)
    print("after perturbation", float(low-delta), float(upper+delta), float(low-upper-2*delta))
    assert low-upper-2*delta > Q(529 if n == 58 else 3830, 100000)
    assert low-delta > Q(5108139 if n == 58 else 5502828, 10**7)
    assert upper+delta < Q(5055224 if n == 58 else 5119755, 10**7)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder", type=Path, default=Path("certificate"))
    parser.add_argument("--propose", action="store_true", help="replace witnesses then verify")
    args = parser.parse_args()
    F = np.empty((4096, 64, 64), dtype=np.float64)
    i, j = np.triu_indices(64)
    for k, block in enumerate(np.split(F, 2)):
        with np.load(args.folder / f"rows{k}.npz") as data:
            v = data["upper"]
            assert v.shape == (2048, 2080) and v.dtype == np.float64
            block[:, i, j] = block[:, j, i] = v
    assert sha256(F.astype("<f8").tobytes()).hexdigest() == DIGEST["F"]
    for n in PARAMS:
        run(args.folder, n, F, args.propose)
