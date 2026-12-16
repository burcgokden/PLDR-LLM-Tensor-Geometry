"""Exact finite certificates for the one-edge theorem.

Run python3 check_all_widths.py. Only the Python 3 standard library is used.
The mathematical reduction of infinitely many cases is in the article.
Here the alphabet is 0,...,d-1, and centered=True deletes the pair (0,0).
"""
from hashlib import shake_256
from itertools import product
from fractions import Fraction as Q
from collections import Counter


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def parameters(d, centered):
    r0 = d*(d+1)//2
    r = r0-int(centered)
    tau = Q(d*(d-2), (d-1)*(d+2)) if centered else Q(d, d+1)
    ratio = Q(d*d*r, r0*(2*r0-r))
    return r, tau, ratio


def boundaries():
    # Both tau and the ratio increase with d and are smaller for C.
    r, tau, ratio = parameters(3, True)
    check((r, tau, ratio) == (5, Q(3,10), Q(15,14)), "width 3")
    check(ratio**128*tau**4 >= 48, "all powers >= 128")
    r, tau, ratio = parameters(64, True)
    check(tau >= Q(19,20) and ratio >= Q(19,10), "width 64")
    check(Q(19,10)**7 * Q(19,20)**4 >= 48, "large widths")
    check(6*2**6 < 385, "repetition threshold")
    print("Analytic threshold comparisons passed.")


def classify(d, N, centered):
    r, tau, _ = parameters(d, centered)
    n, R = d**N, r**N
    m = (n*n+R-1)//R
    check((m-1)*R < n*n <= m*R and m <= 2**N, ("cut",d,N,centered))
    if m == 2**N:
        return "repetition", m
    top, bottom = tau.numerator, tau.denominator
    for b in range(1, N):
        a = N-b
        da, db = d**a, d**b
        ra, rb = r**a, r**b
        k = (m*ra)//da
        if (m*ra >= k*da and k*top >= da*bottom and
                k*rb >= n*db and n*top >= db*bottom):
            return "composition", m
    return "residual", m


def finite_rectangle():
    left = {}
    for centered in (False, True):
        tally = Counter()
        for d in range(3,384):
            for N in range(1,128):
                method, m = classify(d, N, centered)
                tally[method] += 1
                if method == "residual":
                    left[centered,d,N] = m
        check(sum(tally.values()) == 381*127, "grid size")
        print("C" if centered else "I", dict(tally))
    check(left == {(False,6,2):3, (True,3,3):6, (True,3,5):19, (True,4,4):10},
          ("residual list",left))
    print("Four residual cases",left)
    return left


def boxes(d, centered, length):
    letters = []
    for i in range(d):
        for j in range(i, d):
            if i == j == 0 and centered:
                continue
            letters.append(((i, j),) if i == j else ((i, j), (j, i)))
    for word in product(letters, repeat=length):
        pairs = []
        for oriented in product(*word):
            x = y = 0
            for i, j in oriented:
                x, y = d*x+i, d*y+j
            pairs.append((x, y))
        yield pairs


def maps(key, count, width, target):
    """Return count maps, each with width columns of target bits."""
    nbytes = (target+7)//8
    data = shake_256(key.encode("ascii")).digest(count*width*nbytes)
    mask = (1 << target)-1
    def col(t):
        return int.from_bytes(data[t*nbytes:(t+1)*nbytes], 'little') & mask
    return [[col(j*width+i) for i in range(width)] for j in range(count)]


def image_columns(family, basis, target):
    for matrix in family:
        for pairs in basis:
            v = 0
            for x,y in pairs:
                v ^= matrix[x] << (y*target)
            yield v


def eliminate(columns, track=False):
    # pivots use the most significant nonzero bit.
    pivots = {}
    history = {}
    kernel = []
    for i, v in enumerate(columns):
        source = 1 << i if track else 0
        while v:
            k = v.bit_length()-1
            if k not in pivots:
                pivots[k] = v
                if track:
                    history[k] = source
                break
            v ^= pivots[k]
            if track:
                source ^= history[k]
        if not v and track:
            kernel.append(source)
    return pivots, kernel


def indices(v):
    while v:
        i = v.bit_length()-1
        yield i
        v ^= 1 << i


def project(cols, v):
    r = 0
    for i in indices(v):
        r ^= cols[i]
    return r


def quotient(pivots, dim):
    # Normal form of each target unit vector modulo the pivot span.
    out = []
    free = 0
    for i in range(dim):
        if i in pivots:
            out.append(project(out, pivots[i] ^ (1 << i)))
        else:
            out.append(1 << free)
            free += 1
    return out, free


def direct(d, N, centered, m, key):
    n = d**N
    basis = list(boxes(d, centered, N))
    images = image_columns(maps(key, m, n, n), basis, n)
    pivots, _ = eliminate(images)
    return len(pivots), n*n


def residual_columns(first, second, kernel, quotient_map, perturb, n1, n2, n, deficit):
    # Coordinate order in each column of the reduced matrix is
    # y * deficit + s, with y the first right word and s a quotient index.
    for dep in kernel:
        contracted = [[0]*n2 for _ in range(n1)]
        for col in indices(dep):
            j, i = divmod(col, len(first))
            for x,y in first[i]:
                for u in range(n2):
                    contracted[y][u] ^= perturb[j][x*n2+u]
        lookup = [[0]*n2 for _ in range(n2)]
        for v in range(n2):
            q = quotient_map[v*n:(v+1)*n]
            for u in range(n2):
                val = 0
                for y in range(n1):
                    val ^= project(q, contracted[y][u]) << (deficit*y)
                lookup[u][v] = val
        for pairs in second:
            vec = 0
            for u,v in pairs:
                vec ^= lookup[u][v]
            yield vec


def split_check(d, a, b, m, k, key):
    n1, n2 = d**a, d**b
    n = n1*n2
    first = list(boxes(d, True, a))
    second = list(boxes(d, True, b))
    P = list(image_columns(maps(key+'A', m, n1, k), first, k))
    Q = list(image_columns(maps(key+'B', k, n2, n), second, n))
    piv_p, deps = eliminate(P, track=True)
    piv_q, _ = eliminate(Q)
    proj, deficit = quotient(piv_q, n*n2)
    if len(piv_p) != k*n1 or len(piv_q) != len(Q):
        return len(piv_p), len(piv_q), None, None
    if any(project(P,v) != 0 for v in deps) or any(project(proj,v) != 0 for v in Q):
        raise ArithmeticError("Kernel or quotient")
    perturb = maps(key+'D', m, n, n)
    small = residual_columns(first, second, deps, proj, perturb, n1,n2,n,deficit)
    piv_r, _ = eliminate(small)
    return len(piv_p), len(piv_q), len(piv_r), deficit*n1


def residual_checks(left):
    for centered,d,N in ((False,6,2),(True,3,3)):
        m = left[centered,d,N]
        rank, rows = direct(d, N, centered, m, "d"+str(d))
        check(rank == rows, ("direct rank", d, N, rank, rows))
        print("Direct", (d,N), "rank", rank)
    for d,a,b,k,expected in ((3,3,2,87,(2349,2175,324,324)),
                             (4,2,2,50,(800,4050,736,736))):
        m = left[True,d,a+b]
        result = split_check(d, a, b, m, k, "d"+str(d))
        check(result == expected, ("split ranks",d,a,b,result))
        print("First order", (d,a+b), "ranks and required residual", result)


if __name__ == "__main__":
    boundaries()
    residual_checks(finite_rectangle())
    print("All finite comparisons and rank certificates passed.")
