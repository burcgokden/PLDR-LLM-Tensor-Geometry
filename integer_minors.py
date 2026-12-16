"""Reconstruct the centered width-three certificates of Appendix C.

The slice alphabet omits 00. Power three uses dense maps and power five uses
sparse graded maps. The modular helper computes residues on a common prefix.
Python reconstructs signed determinants under a squared Hadamard bound.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from hashlib import sha256, shake_256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np


def splitmix():
    """Low bits of the Appendix B seed-one SplitMix64 stream."""
    x, mask = 1, (1 << 64)-1
    while True:
        x = (x+0x9e3779b97f4a7c15) & mask
        z = ((x ^ (x >> 30))*0xbf58476d1ce4e5b9) & mask
        z = ((z ^ (z >> 27))*0x94d049bb133111eb) & mask
        yield (z ^ (z >> 31)) & 1


def ternary(word):
    n = 0
    for digit in word:
        n = 3*n+digit
    return n


def pivot_order(matrix):
    """Move the first independent columns over F₂ to the front in scan order."""
    keep, pivots = [], {}
    for index, column in enumerate(np.packbits(matrix.T % 2, axis=1, bitorder="little")):
        v = int.from_bytes(column, "little")
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
            keep.append(index)
            if len(keep) == matrix.shape[0]:
                break
    assert len(keep) == matrix.shape[0]
    return keep + sorted(set(range(matrix.shape[1]))-set(keep))


def block(grade):
    """Rows (y,j) for one grade. Grade −1 requests power three with rows (i,y)."""
    small = grade == -1
    power = 3 if small else 5
    n = 3**power
    if small:
        entries = np.fromiter(splitmix(), np.uint8, 6*n*n).reshape(6, n, n)
        shifts = [None]*6
    else:
        assert 0 <= grade < 27
        counts = [1, 1, 0, 0, 0, 2, 1, 0, 1,  0, 1, 2, 1, 1, 0, 1, 1, 0,
                  2, 0, 0, 1, 1, 0, 0, 1, 1]
        shifts = [z for z, m in zip(product(range(3), repeat=3), counts, strict=True)
                  for _ in range(m)]
        data = shake_256(b"C5-0").digest(19*n*9)
        entries = np.frombuffer(data, np.uint8).reshape(19, n, 9) % 4 != 0

    letters = [(0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    boxes = list(product(letters, repeat=power))
    matrix = np.zeros((729, 750) if small else (2187, 2300), np.uint8)
    j = 0
    for label, shift in enumerate(shifts):
        for box in boxes:
            if not small:
                a, b, c, d, e = map(sum, box)
                degree = (a+d+e, b+d+2*e, c+d+e)
                if ternary((x+y) % 3 for x, y in zip(shift, degree)) != grade:
                    continue
            # Opposite y is uniquely determined by x in each box.
            for x in product(*(sorted(set(pair)) for pair in box)):
                y = ternary(sum(pair)-i for pair, i in zip(box, x))
                if small:
                    matrix[y::n, j] = entries[label, :, ternary(x)]
                else:
                    matrix[9*y:9*y+9, j] = entries[label, ternary(x)]
            j += 1
    if small:
        assert j == 750
        return matrix[:, :732]
    matrix = matrix[:, :j]
    return matrix[:, pivot_order(matrix)]


def primes_for(limit):
    """Accumulate distinct descending primes until their squared product exceeds limit."""
    p, modulus = 1 << 25, 1
    while modulus*modulus <= limit:
        p -= 1
        if p % 2 and all(p % i for i in range(3, isqrt(p)+1, 2)):
            yield p
            modulus *= p


def residues(matrix, primes, executable):
    n, m = matrix.shape
    with TemporaryDirectory() as directory:
        file = Path(directory)/"block.bin"
        matrix.tofile(file)
        result = subprocess.run([str(executable), str(n), str(file)],
                                input="".join(f"{p}\n" for p in primes),
                                capture_output=True, text=True, check=True)
    # This reader is also imported by the modular cross-check, including under -O.
    lines = result.stdout.splitlines()
    if len(lines) != len(primes):
        raise ValueError(f"Expected {len(primes)} prime rows, received {len(lines)}")
    rows = []
    for i, (p, line) in enumerate(zip(primes, lines, strict=True), 1):
        fields = line.split()
        if len(fields) != m-n+2:
            raise ValueError(f"Row {i}: expected a prime and {m-n+1} residues")
        try:
            row = list(map(int, fields))
        except ValueError as exc:
            raise ValueError(f"Row {i}: noninteger field") from exc
        if row[0] != p:
            raise ValueError(f"Row {i}: expected prime {p}, received {row[0]}")
        if any(not 0 <= v < p for v in row[1:]):
            raise ValueError(f"Row {i}: residue outside [0, {p})")
        rows.append(row)
    return rows


def maximal_minors(matrix, executable):
    """Reconstruct all signed minors with a common prefix of n-1 columns."""
    n, m = matrix.shape
    assert matrix.dtype in (np.uint8, np.int8) and np.abs(matrix.astype(np.int16)).max() <= 1
    norms = np.count_nonzero(matrix, axis=0).tolist()
    # Four times a common squared Hadamard bound for all appended columns.
    limit = 4*prod(norms[:n-1])*max(norms[n-1:])
    primes = list(primes_for(limit))
    modulus = 1
    values = [0]*(m-n+1)
    for p, *row in residues(matrix, primes, executable):
        inverse = pow(modulus, -1, p)
        values = [z+modulus*((u-z)*inverse % p) for z, u in zip(values, row)]
        modulus *= p
    values = [z if 2*z < modulus else z-modulus for z in values]
    assert 4*max(v*v for v in values) <= limit < modulus**2
    return values, len(primes)


def verify(grade, executable):
    matrix = block(grade)
    values, count = maximal_minors(matrix, executable)
    # Each extra minor uses columns 1..2185 followed by i and j (one-based).
    extra = {11: [(7, 2187, 2188, 4)], 15: [(3, 2187, 2188, 2)],
             16: [(11, 2187, 2188, 1)], 23: [(3, 2187, 2190, 2), (5, 2187, 2188, 3)],
             24: [(3, 2189, 2190, 2)]}
    residual = gcd(*values)
    assert residual == {11: 7, 15: 3, 16: 11, 23: 15, 24: 3}.get(grade, 1)
    records = []
    for p, i, j, residue in extra.get(grade, []):
        assert residual % p == 0
        minor = matrix[:, list(range(2185))+[i-1, j-1]]
        assert residues(minor, [p], executable)[0][1] == residue and 0 < residue < p
        records.append((grade, p, i, j, residue))
        while residual % p == 0:
            residual //= p
    assert residual == 1
    print("grade", grade, "columns", matrix.shape[1], "primes", count,
          "initial gcd", gcd(*values), flush=True)
    return values, records


def reconstruct(executable, workers):
    run = partial(verify, executable=executable.resolve(strict=True))
    small, _ = run(-1)
    assert [v % 1000000007 for v in small] == [608088146, 288314081, 831073973, 932376074]
    with ProcessPoolExecutor(workers) as pool:
        blocks = list(pool.map(run, range(27)))
    large = [x for values, _ in blocks for x in values]
    assert len(large) == 353
    digest = sha256("".join(f"{v}\n" for v in large).encode("ascii")).hexdigest()
    assert digest == "4c38f051a439cd0e7bdefd95a31d8958bf8ecf64dcb9b178ad59a9a31542fb3d"
    lines = [f"3 -1 {j} {v}" for j, v in enumerate(small, 729)]
    for grade, (values, records) in enumerate(blocks):
        lines.extend(f"5 {grade} {j} {v}" for j, v in enumerate(values, 2187))
        lines.extend("mod " + " ".join(map(str, row)) for row in records)
    return ("\n".join(lines)+"\n").encode("ascii")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path, help="compiled integer_minors.cpp")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--save", type=Path, help="write a new file instead of comparing the archive")
    args = parser.parse_args()
    data = reconstruct(args.executable, args.workers)
    if args.save is not None:
        with args.save.open("xb") as f:
            f.write(data)
    else:
        assert data == Path(__file__).with_suffix(".txt").read_bytes()
    print("Verified four power-three minors, 353 power-five minors and six extra residues.")
