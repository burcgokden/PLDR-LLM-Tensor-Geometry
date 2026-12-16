"""Compare the modular minor kernel with independent last-pivot elimination."""
from math import isqrt
from pathlib import Path
from random import Random
import sys

import numpy as np
from integer_minors import residues


def det_mod(mat, p):
    A = (mat.astype(np.int64) % p).copy()
    ans = 1
    for c in range(len(A)):
        idx = np.flatnonzero(A[c:, c])
        if not len(idx):
            return 0
        i = c+int(idx[-1])
        if i != c:
            A[[i, c]] = A[[c, i]]
            ans = -ans
        v = int(A[c, c])
        ans = (ans*v) % p
        row = (A[c, c:]*pow(v, -1, p)) % p
        A[c+1:, c:] = (A[c+1:, c:]-A[c+1:, c, None]*row) % p
    return ans


def check(binary):
    rng = Random(2291)
    count = 0
    primes = [2, 3, 7, 101, 65537, 33554393]
    for p in primes:
        if p < 2 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
            raise ArithmeticError(f"Modulus {p} is not prime")
    for n in (2, 7, 63, 64, 65, 129, 194):
        A = np.array(rng.choices([-1, 0, 1], k=n*(n+3)), dtype=np.int8).reshape(n, n+3)
        for singular in [False, True]:
            if singular:
                A[:, 0] = 0
            height = (625, 729, 1296, 2048, 2187)[n % 5]
            R = np.zeros((height, height+3), np.int8)
            pad = height-n
            R[:n, :n-1] = A[:, :n-1]
            R[n:, n-1:height-1] = np.eye(pad, dtype=np.int8)
            R[:n, height-1:] = A[:, n-1:]
            if pad % 2:  # compensate the last selected column crossing the identity block
                R[[0, 1]] = R[[1, 0]]
            R = np.roll(R, 2, axis=0)  # even permutation
            for p, *values in residues(R, primes, binary):
                for j, actual in enumerate(values, n-1):
                    expected = det_mod(A[:, [*range(n-1), j]], p)
                    if actual != expected:
                        raise ArithmeticError(
                            f"Residue mismatch for n={n}, singular={singular}, p={p}, "
                            f"column={j}: expected {expected}, received {actual}")
                    count += 1
    if count != 336:
        raise ArithmeticError(f"Expected 336 residues, compared {count}")
    print("modular checks", count)


if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else "integer_minors").resolve())
