"""Reconstruct the three additional integral witnesses of Theorem C.1.

The prime computations use the same signed integer kernel as the centered
width-three certificates. The archive order is I5, I6, then C4 grades 0..31.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from hashlib import sha256, shake_256
from math import gcd
from pathlib import Path

import numpy as np

from check_integral import DIGEST, EXTRA, INITIAL
from integer_minors import maximal_minors, pivot_order, residues


def word_pairs(d, power, centered):
    """List ordered pairs x,y and the lexicographic box number of each."""
    n = d**power
    x, y = np.indices((n, n)).reshape(2, -1)
    box = np.zeros_like(x)
    valid = np.ones_like(x, dtype=bool)
    for e in reversed(range(power)):
        u, v = x // d**e % d, y // d**e % d
        i, j = np.minimum(u, v), np.maximum(u, v)
        index = i*d - i*(i+1)//2 + j - int(centered)
        valid &= index >= 0
        box = box*(d*(d+1)//2-int(centered)) + index
    return x[valid], y[valid], box[valid]


def low_bits(seed, count):
    return np.frombuffer(shake_256(seed).digest(count), np.uint8).astype(np.int8) & 1


def ordinary(d):
    n = d*d
    x, y, box = word_pairs(d, 2, False)
    dimension = (d*(d+1)//2)**2
    out = np.zeros((n, n, 3, dimension), dtype=np.int8)
    seed = {5: b"I5-1", 6: b"I6-0"}[d]
    for label, left in enumerate(low_bits(seed, 3*n*n).reshape(3, n, n)):
        out[:, y, label, box] = left[:, x]
    return out.reshape(n*n, 3*dimension)


def signed_entries():
    """SplitMix64 counters starting after the first increment, modulo 2^64."""
    z = np.uint64(6416) + np.arange(1, 5121, dtype=np.uint64)*np.uint64(0x9E3779B97F4A7C15)
    for shift, multiplier in [(30, 0xBF58476D1CE4E5B9), (27, 0x94D049BB133111EB)]:
        z = (z ^ (z >> shift))*np.uint64(multiplier)
    z ^= z >> 31
    bits = np.bitwise_or.reduce(z.reshape(-1, 2), axis=1).astype(np.uint8)
    signs = 1 - 2*low_bits(b"S15", 8*len(bits))
    return (signs*np.unpackbits(bits, bitorder="little").astype(np.int8)).reshape(10, 256, 8)


def centered(grade):
    table = np.array([[0, 2, 28, 30], [0, 21, 15, 26],
                      [0, 31, 27, 4], [0, 10, 25, 19]])
    digits = np.indices((4,)*4).reshape(4, 256)
    phi = np.bitwise_xor.reduce(table[np.arange(4)[:, None], digits], axis=0)
    shifts = np.array([0, 3, 5, 5, 6, 17, 18, 20, 23, 23])
    x, y, box = word_pairs(4, 4, True)
    assert len(x) == 15**4
    labels, pairs = np.where((shifts[:, None] ^ phi[x] ^ phi[y]) == grade)
    keys, columns = np.unique(labels*9**4+box[pairs], return_inverse=True)
    expected = 2058 if grade in (5, 23) else 2049 if grade in (0, 3, 6, 17, 18, 20) else 2050
    assert len(keys) == expected
    matrix = np.zeros((256, 8, len(keys)), dtype=np.int8)
    matrix[y[pairs], :, columns] = signed_entries()[labels, x[pairs]]
    return matrix.reshape(2048, len(keys))


def verify(grade, executable):
    matrix = ordinary(-grade) if grade < 0 else centered(grade)
    matrix = matrix[:, pivot_order(matrix)]
    n, m = matrix.shape
    values, count = maximal_minors(matrix, executable)
    assert values[0] % 2 == 1
    divisor = gcd(*values)
    assert divisor == INITIAL.get(grade, 1)
    for p, i, j, residue in EXTRA.get(grade, []):
        assert 1 <= i <= n < j <= m and divisor % p == 0
        cols = [col for col in range(n) if col != i-1] + [j-1]
        assert residues(matrix[:, cols], [p], executable)[0][1] == residue != 0
        while divisor % p == 0:
            divisor //= p
    assert divisor == 1
    print("grade", grade, "shape", matrix.shape, "primes", count, "gcd", gcd(*values), flush=True)
    return grade, n, values


def reconstruct(executable, workers):
    jobs = [-5, -6, *range(32)]
    run = partial(verify, executable=executable.resolve(strict=True))
    with ProcessPoolExecutor(workers) as pool:
        blocks = list(pool.map(run, jobs))
    assert sum(n+len(v)-1 for g, n, v in blocks if g >= 0) == 65610
    values = [d for _, _, ds in blocks for d in ds]
    assert len(values) == 185
    assert sha256("".join(f"{d}\n" for d in values).encode("ascii")).hexdigest() == DIGEST
    lines = []
    for grade, n, ds in blocks:
        lines.extend(f"{grade} {j} {d}" for j, d in enumerate(ds, n))
        for p, i, j, residue in EXTRA.get(grade, []):
            lines.append(f"mod {grade} {p} {i} {j} {residue}")
    return ("\n".join(lines)+"\n").encode("ascii")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path, help="compiled integer_minors.cpp")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--save", type=Path, help="write a fresh archive to a new file")
    args = parser.parse_args()
    data = reconstruct(args.executable, args.workers)
    if args.save is None:
        assert data == Path(__file__).with_suffix(".txt").read_bytes()
    else:
        with args.save.open("xb") as out:
            out.write(data)
    print("Verified 185 signed determinants, nine residues and the digest.")
