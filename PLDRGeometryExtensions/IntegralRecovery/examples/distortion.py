"""Check both lower bounds with an explicit correction exponent."""
from fractions import Fraction as F


def bounds(delta_n, labels, a, b):
    if a <= 0:
        raise ValueError("The finite bounds require a > 0")
    deficit = 1 - labels * delta_n
    clipped = max(F(0), deficit)
    return max(F(0), deficit - F(2*b, a)), clipped / 4**b, clipped + delta_n


x = F(5, 9)**2
for a, b, det, grid in [(1, 0, F(31, 81), F(31, 81)),
                        (1, 1, F(0), F(31, 324)),
                        (4, 1, F(0), F(31, 324)),
                        (8, 1, F(43, 324), F(31, 324))]:
    if bounds(x, 2, a, b) != (det, grid, F(56, 81)):
        raise ValueError((a, b))
try:
    bounds(x, 2, 0, 0)
except ValueError:
    pass
else:
    raise ValueError("An unrestricted correction can absorb the target")
print("Centered width three, 31/81, 31/324 and 56/81 checked")


def precision(width, centered, n, b):
    q = 2 * (width if centered else 1)
    return min(b, n*((q & -q).bit_length()-1))


for centered in (False, True):
    for n in (0, 1, 2):
        dimension = 3**(2*n)
        delta_n = F(6-int(centered), 9)**n
        for labels in (0, 2):
            uncovered = max(0, dimension-labels*(6-int(centered))**n)
            # Two matching diagonal blocks contribute equally, with zero off-diagonal loss.
            if F(2*uncovered, 2*dimension) != max(0, 1-labels*delta_n):
                raise ValueError("Incorrect two-token normalization")
        if precision(3, centered, n, 3) != n:
            raise ValueError("Wrong grid for width three")
if [precision(3, True, 2, b) for b in (2, 3)] != [2, 2] or precision(4, True, 2, 9) != 6:
    raise ValueError("Denominator saturation")
if 1-2*x != F(31, 81) or bounds(x, 2, 1, 1)[1] != F(31, 324):
    raise ValueError("Correction-free comparison")


def projector(w, centered):
    """Use the exact common denominator, so P^2=P reduces to a matrix product in Z."""
    from math import lcm
    units = [(i, j) for i in range(w) for j in range(w)]
    def coeff(i, j, k, ell):
        sym = F(int((i, j) == (k, ell)) + int((j, i) == (k, ell)), 2)
        return sym - F(int(centered), w*w)
    p = [[coeff(i, j, k, ell) for k, ell in units] for i, j in units]
    den = lcm(*(z.denominator for row in p for z in row))
    a = [[int(z*den) for z in row] for row in p]
    for i, row in enumerate(a):
        for j, col in enumerate(a):
            if row[j] != col[i] or sum(x*y for x, y in zip(row, col)) != den*row[j]:
                raise ValueError("Symmetry or idempotence")
    trace = sum(row[i] for i, row in enumerate(a))
    residual = sum((den*(i == j)-entry)**2 for i, row in enumerate(a) for j, entry in enumerate(row))
    rank = w*(w+1)//2 - int(centered)
    if trace != den*rank or residual != den**2*(w*w-rank):
        raise ValueError("Projector rank or squared mass")
    return den, F(residual, den**2*w**2)


for w, denominator in [(3, 18), (4, 16), (5, 50), (6, 36), (8, 64)]:
    if projector(w, False)[0] != 2 or projector(w, True)[0] != denominator:
        raise ValueError("One-copy grid")
if projector(4, True) != (16, F(7, 16)) or precision(4, True, 1, 4) != 3:
    raise ValueError("Real and integral sites at width four")
print("Exact symmetric projectors, ranks, grids and residuals at five widths checked")


def corner_rows(w):
    """Carry the two integral input maps, centering and output differences on each unit."""
    rows = {}
    for i in range(w):
        for j in range(w):
            x = [int(i == 0 or i == u) for u in range(w)]
            y = [int(j == 0 or j == u) for u in range(w)]
            # R is 2w times the centered symmetric product.
            r = [[x[u]*(w*y[v]-sum(y)) + y[u]*(w*x[v]-sum(x))
                  for v in range(w)] for u in range(w)]
            row = {}
            for u in range(w):
                for v in range(w):
                    z = (r[0][u+v]-r[0][0] if u*v == 0 else
                         r[u][v]-r[u][0]-r[0][v]+r[0][0])
                    expected = 0 if u == v == 0 else int((i, j) == (u, v)) + int((i, j) == (v, u))
                    if z != w*expected:
                        raise ValueError("Incorrect contrast")
                    if z:
                        row[u, v] = z//w
            rows[i, j] = row
    return rows


def corner(w, n):
    from itertools import product
    from math import gcd, prod
    one = corner_rows(w)
    rows = {p: {tuple(q for q, _ in terms): prod(c for _, c in terms)
                for terms in product(*(one[i].items() for i in p))}
            for p in product(one, repeat=n)}
    scale, rank = 2**n, (w*(w+1)//2-1)**n
    trace = residual = divisor = 0
    for p, row in rows.items():
        squared = {}
        for q, value in row.items():
            if rows[q].get(p) != value:
                raise ValueError("Asymmetric product")
            divisor = gcd(divisor, value)
            for k, v in rows[q].items():
                squared[k] = squared.get(k, 0) + value*v
        if squared != {q: scale*v for q, v in row.items()}:
            raise ValueError("Scaled projector identity")
        trace += row.get(p, 0)
        residual += (scale-row.get(p, 0))**2 + sum(v*v for q, v in row.items() if q != p)
    if divisor != 1 or trace != scale*rank or residual != scale**2*(w**(2*n)-rank):
        raise ValueError("Wrong precision, rank or loss")
    return residual


for n, limit in [(1, 12), (2, 6), (3, 3)]:
    for w in range(3, limit+1):
        corner(w, n)
# Only matching token blocks contribute.
if 2*corner(3, 2) != 1792 or F(1792, 16*2*81) != F(56, 81) or F(corner(4, 1), 4*16) != F(7, 16):
    raise ValueError("One-label normalization")
print("Integral centered one-label witnesses, 16 width and power pairs checked")
