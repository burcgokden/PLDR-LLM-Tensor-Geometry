"""Strict cutoff, including equality and arbitrary repetitions of either sign."""
from fractions import Fraction as F
from itertools import product


def require(ok, label):
    if not ok:
        raise ValueError(label)


rows = [(1,F(s,2000)) for s in [1,-1]*2]
tau = F(1,1000)
require(sum(y for _,y in rows) == 0,
        'sum(y for _,y in rows) == 0')
eigs = [4,sum(y*y for _,y in rows)]
require(eigs[1] == tau*tau and sum(l > tau*tau for l in eigs) == 1,
        'eigs[1] == tau*tau and sum(l > tau*tau for l in eigs) == 1')
require(sum(l > 1 for l in [1,1]) == 0 and F(1,1) == 1,
        'sum(l > 1 for l in [1,1]) == 0 and F(1,1) == 1')
for w in product(range(4), repeat=4):
    a = sum(w)
    b = sum(n*y for n,(_,y) in zip(w,rows))
    c = sum(n*y*y for n,(_,y) in zip(w,rows))
    require(2000**2*c == a, "squared column norm ratio")
    if a and w[0]+w[2] == w[1]+w[3]:
        require(b == 0 and c > 0, "balanced signs attain condition number 2000")
    require(c <= tau*tau*a,
            'c <= tau*tau*a')
    require((a*c > b*b) == bool((w[0]+w[2])*(w[1]+w[3])),
            '(a*c > b*b) == bool((w[0]+w[2])*(w[1]+w[3]))')


def score(energy, spectrum, threshold):
    # One row per call and target rank equal to the number of calls.
    return threshold**2 * sum(g / lam for g, lam in
                              zip(sorted(energy), sorted(spectrum), strict=True))


def passes(value):
    return value < 1


def joint_test():
    rows = [(F(1), F(1, 2)), (F(2), -F(1, 4))]
    require(sum(x*y for x, y in rows) == 0, "orthogonal columns")
    large = sum(x*x for x, y in rows)
    small = sum(y*y for x, y in rows)
    a, b = sorted(x*x for x, y in rows)
    cutoff = F(1, 2)**2
    old = (cutoff*a/small, cutoff*(a+b)/large)
    joint = score([a, b], [large, small], F(1, 2))
    require(old == (F(4, 5), F(1, 4)), "individual tests")
    require(joint == 1 and not passes(joint) and joint <= 1,
            "changing the strict test to <= admits equality")


def mixture_test():
    j = [[int(i == k) - F(4, 15) for k in range(3)] for i in range(3)]

    def apply(v):
        return [sum(a*b for a, b in zip(row, v, strict=True)) for row in j]

    directions = [(1, -1, 0), (1, 1, -2), (1, 1, 1)]
    eigenvalues = [F(1), F(1), F(1, 5)]
    for v, lam in zip(directions, eigenvalues, strict=True):
        require(apply(v) == [lam*a for a in v], "rational eigenpair")
    spectrum = [lam**2 for lam in eigenvalues]
    cutoff = F(1, 3)
    require(sum(lam > cutoff**2 for lam in spectrum) == 2, "equal weights")
    pure = [[a*a / sum(b*b for b in v) for a in apply(v)] for v in directions[:2]]
    mean = [(a + b)/2 for a, b in zip(*pure, strict=True)]
    require(mean == [F(1, 3)]*3 and score(mean, spectrum, cutoff) == 1,
            "common mixture excludes rank three")
    premature = sum(score(g, spectrum, cutoff) for g in pure)/2
    require(passes(premature) and all(passes(score(g, spectrum, cutoff)) for g in pure),
            "averaging scores after sorting misses the exclusion")


joint_test()
mixture_test()
print("Mixture, identity, threshold equality, coupled exclusion and 256 repetition patterns checked")


def rescale(energies, weights):
    if any(g <= 0 for g in energies):
        raise ValueError("Positive directional energy required")
    return [w*g for g, w in zip(energies, weights, strict=True)]


try:
    rescale([0, 1], [0, 1])
except ValueError:
    pass
else:
    raise ValueError("Normalized a zero-energy call")
for weights in product(range(4), repeat=2):
    g = [F(1), F(4)]
    u = rescale(g, weights)
    require([v/e for v, e in zip(u, g, strict=True)] == list(weights), "weight bijection")
    # e1 and e2 are unit directions. The first call is exactly at the cutoff.
    weak = [F(1, 4), F(1, 16)]
    require(sum(w*y for w, y in zip(weights, weak, strict=True)) <= sum(u)/4,
            "paired directions including repeated, singular and zero stacks")
require(not passes(F(1)), "identity at cutoff one")


# Squared horizontal projections of e1 and e2 on three axes 120 degrees apart.
# The reference is a half-mixture. The weak witness is vertical.
for xx, yy in [(1, 0), (F(1, 4), F(3, 4)), (F(1, 4), F(3, 4))]:
    require(F(1, 8) == F(1, 4)*(xx+yy)/2, "mixed equality at the cutoff")
require(all(sum(signs) != 0 for signs in product((-1, 1), repeat=3)),
        "pure projections cannot have the required sum")
