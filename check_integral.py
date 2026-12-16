"""Exact finite grid, rounded tests and archive arithmetic for Theorem C.1.

Run with Python 3, assertions enabled. Regenerate the actual determinants
from the defining matrices with integer_minors.py and integer_blocks.py.
"""
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path

from check_all_widths import boxes, eliminate, image_columns, maps
from check_proofs import minor_certificates, rates, rounded_rectangles

DIGEST = "f2ab7ec1aa8ada846d9cb941f8fc1d5aa1d09e153502cc791f97890bbf2cd2bd"
# Grade to (prime, deleted pivot position, appended position, residue).
# Positions refer to the reordered columns and start at one.
EXTRA = {
    1: [(5, 2047, 2049, 1), (7, 2047, 2050, 3)],
    6: [(7, 2047, 2049, 6)],
    12: [(3, 2047, 2049, 2)],
    15: [(3, 2046, 2049, 1)],
    21: [(3, 2045, 2049, 2)],
    23: [(3, 2046, 2049, 2), (17, 2047, 2049, 13)],
    24: [(3, 2047, 2049, 2)],
}
INITIAL = {1: 35, 6: 7, 12: 3, 15: 3, 21: 3, 23: 459, 24: 3}


def archive():
    lines = iter(Path(__file__).with_name("integer_blocks.txt").read_text("ascii").splitlines())
    signed = []
    for g in [-5, -6, *range(32)]:
        if g < 0:
            n, end = (625, 675) if g == -5 else (1296, 1323)
        else:
            n = 2048
            end = 2058 if g in (5, 23) else 2049 if g in (0, 3, 6, 17, 18, 20) else 2050
        block = []
        for j in range(n, end+1):
            grade, index, value = map(int, next(lines).split())
            assert (grade, index) == (g, j)
            block.append(value)
        signed.extend(block)
        divisor = gcd(*block)
        assert block[0] % 2 and divisor == INITIAL.get(g, 1)
        for p, i, j, residue in EXTRA.get(g, []):
            assert next(lines) == f"mod {g} {p} {i} {j} {residue}"
            assert 1 <= i <= n < j <= end and divisor % p == 0 and 0 < residue < p
            while divisor % p == 0:
                divisor //= p
        assert divisor == 1
    assert next(lines, None) is None and len(signed) == 185
    assert sha256("".join(f"{v}\n" for v in signed).encode("ascii")).hexdigest() == DIGEST


def ceildiv(a, b):
    return -(-a//b)


def scan(centered):
    counts, rest = Counter(), {}
    for d in range(3, 22528):
        r, tau = rates(d, centered)
        u, v = tau.numerator, tau.denominator
        n = R = 1
        for N in range(1, 180 if d < 64 else 12):
            n *= d
            R *= r
            m = ceildiv(n*n, R)
            if m == 1 << N:
                counts["repeat"] += 1
                continue
            for j in range(1, N):
                b, B = d**j, r**j
                k = m*(R//B)//(n//b)-4
                if k*u >= (n//b)*v and n*u >= b*v and k*B >= (n+4)*b:
                    counts["compose"] += 1
                    break
            else:
                rest[d, N] = m
    summary = counts["repeat"], counts["compose"], len(rest)
    assert sum(summary) == 258023
    assert summary == ((206902, 51110, 11) if centered else (206880, 51134, 9))
    print("C" if centered else "I", "repeat, compose, remaining", summary)
    return rest


def block(d, centered, power, q, labels, seed=None):
    r, tau = rates(d, centered)
    u, v = tau.numerator, tau.denominator
    b, R = d**power, r**power
    gaps = [labels*(R-R*(b-t)*(b*v-u*t)//(b*b*v))-t*(q+b-t)
            for t in range(1, min(b, q)+1)]
    assert min(gaps) >= 1
    p = 3 if seed else 2
    assert sum(4*p**(64-min(g, 64)) for g in gaps) < p**64
    if seed:
        cols = image_columns(maps(seed, labels, b, q), list(boxes(d, centered, power)), q)
        assert len(eliminate(cols)[0]) == b*q
    print("block", d, centered, power, q, labels, "min gap", min(gaps),
          "binary rank" if seed else "all primes", b*q if seed else "")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert 15**180*3**4 > 1512*14**180*10**4
    assert 19**16 > 1512*10**12*20**4 and 11*2048 < 22529
    archive()
    small = rounded_rectangles() | {(True, N) for N in minor_certificates()}
    splits = [{(4, 2): None, (4, 3): None, (5, 3): (2, 44), (8, 4): (3, 911),
               (9, 3): (2, 149)},
              {(4, 3): (1, 13), (4, 5): (1, 40), (5, 3): (1, 16), (6, 3): (2, 66),
               (7, 3): (2, 89), (19, 3): (2, 692)}]
    for centered in (False, True):
        rest = scan(centered)
        special = {(4, 4): 10} if centered else {(5, 2): 3, (6, 2): 3}
        for key, m in special.items():
            assert rest.pop(key) == m
        for flag, power in small:
            if flag == centered:
                rest.pop((3, power))
        assert rest.keys() == splits[centered].keys()
        for (d, N), m in rest.items():
            split = splits[centered][d, N]
            if split:
                i, k = split
                block(d, centered, i, k, m, "Aux0" if d == 4 else None)
                block(d, centered, N-i, d**N, k, "Aux1" if d == 7 else None)
            else:
                block(d, centered, N, d**N, m, "Aux0" if N == 2 else None)
    print("All finite cases covered. Verified archive arithmetic for 542 minors and 15 residues.")


if __name__ == "__main__":
    main()
