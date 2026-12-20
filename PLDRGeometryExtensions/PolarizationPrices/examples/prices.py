"""Normalize the centered law and check the three marginal products exactly."""
from fractions import Fraction as F
from collections import defaultdict


def require(ok, label):
    if not ok:
        raise ValueError(label)


for d in range(2,10):
    p = {(i,j): F(1,d*d-1) if i*j == 0 else F(1+(i==j),d*(d+1))
         for i in range(d) for j in range(d) if i+j}
    require(sum(p.values()) == 1,
            'sum(p.values()) == 1')
    require(sum(v for (i,j),v in p.items() if not i*j) == F(2,d+1),
            'sum(v for (i,j),v in p.items() if not i*j) == F(2,d+1)')
    a,b,c = (defaultdict(F) for _ in range(3))
    for (i,j),v in p.items():
        a[i] += v
        b[j] += v
        c[tuple(sorted((i,j)))] += v
    require(len({a[i]*b[j]*c[tuple(sorted((i,j)))] for i,j in p}) == 1,
            'len({a[i]*b[j]*c[tuple(sorted((i,j)))] for i,j in p}) == 1')


def price_laws():
    def margins(p):
        a, b, c = (defaultdict(F) for _ in range(3))
        for (i, j), x in p.items():
            a[i] += x
            b[j] += x
            c[tuple(sorted((i, j)))] += x
        return a, b, c

    p = {(i, j): F(1, 15) if i*j == 0 else F(1 + (i == j), 20)
         for i in range(4) for j in range(4) if i + j}
    q = p.copy()
    for i, j in [(1, 2), (2, 3), (3, 1)]:
        q[i, j] += F(1, 40)
        q[j, i] -= F(1, 40)
    require(min(q.values()) >= 0 and sum(p.values()) == sum(q.values()) == 1,
            "probability laws")
    require(p != q and margins(p) == margins(q), "matching marginals")


price_laws()
print("Optimal marginal products checked at widths 2 through 9 and nonuniqueness at width 4")
