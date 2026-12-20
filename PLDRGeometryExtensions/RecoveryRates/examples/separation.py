"""The one-copy diagonal identity fails on an entangled word in the square."""
from fractions import Fraction as F
from itertools import product


def require(ok, label):
    if not ok:
        raise ValueError(label)


def coeff(i,j,t,c):
    scale = F(2-t if i < j else t if i > j else 1,2)
    return [scale*((x==i)*((y==j)-F(c,3))+(x==j)*((y==i)-F(c,3)))
            for x,y in product(range(3),repeat=2)]


def diagonal(t,c,n):
    result = [0]*9**n
    for i,j in product(range(2),repeat=2):
        m = coeff(i,j,t,c)
        term = m if n == 1 else [a*b for a,b in product(m,repeat=2)]
        result = [x+y for x,y in zip(result,term)]
    return result


for c,t in product([0,1],[0,1,F(1,10)]):
    require(diagonal(t,c,1) == diagonal(1,c,1),
            'diagonal(t,c,1) == diagonal(1,c,1)')
    diff = [x-y for x,y in zip(diagonal(t,c,2),diagonal(1,c,2))]
    require(diff == [2*(1-t)**2*a*b for a,b in product(coeff(0,1,1,c),repeat=2)],
            'diff == [2*(1-t)**2*a*b for a,b in product(coeff(0,1,1,c),repeat=2)]')
    require(any(diff) == (t != 1),
            'any(diff) == (t != 1)')
require(64**10 == 2**60 and -(-(64**20)//(2079**10)) == 882,
        '64**10 == 2**60 and -(-(64**20)//(2079**10)) == 882')
print("Width-three squares checked for both projections and three parameters")


def column_rank(rows):
    basis = {}
    for row in rows:
        x = list(map(F, row))
        for i in sorted(basis):
            x = [a-x[i]*b for a, b in zip(x, basis[i], strict=True)]
        pivot = next((i for i, y in enumerate(x) if y), None)
        if pivot is not None:
            basis[pivot] = [y/x[pivot] for y in x]
    return len(basis)


for c, t in product([0, 1], [F(-1), F(0), F(1, 10), F(1), F(2), F(5, 2)]):
    for k in (1, 2, 3):
        # Identity pivot block with a nonzero tail on every basis vector.
        vectors = [[int(i == j) if i < k else i+j+1 for i in range(3)] for j in range(k)]
        images = [[sum(v[j]*coeff(i, j, t, c)[l] for j in range(3)) for l in range(9)]
                  for i in range(3) for v in vectors]
        bound = k if t in (0, 2) else k*(k+1)//2 + k*(3-k) - c
        require(column_rank(images) >= bound, "restricted image dimension")
        if k == 3:
            require(column_rank(images) == 6-c, "whole space")
    if t in (0, 2):
        pivot = 0 if t == 0 else 2
        require(column_rank([coeff(i, pivot, t, c) for i in range(3)]) == 1, "endpoint line")
