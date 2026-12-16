"""Rational certificate for the optimal common description in Appendix A.

The contacts come from the two posterior laws in the article. We enclose
their coordinates and the dual weights, prove the mass inequality on every
face, and return bounds on the cubes for the logarithm test in check_masks.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from fractions import Fraction as F
from itertools import product
from math import comb


SCALE = 10**11
LOW = (56379329585, 65757755580, 69546836011)
HIGH = tuple(v+1 for v in LOW)


def enclosures():
    def sign_polynomial(t):
        q = 1/(1+t*t)
        p = 2/(1+t)-q
        return p**3*t*t*(5-4*p)**2 - (1-p)**3*(1+4*p)**2

    left, right = (F(i, 10**16) for i in (54969746622659, 54969746622660))
    assert sign_polynomial(left)*sign_polynomial(right) < 0
    q, Q = 1/(1+right**2), 1/(1+left**2)
    p, P = 2/(1+right)-Q, 2/(1+left)-q
    assert 0 < p < P < 1 and 0 < q < Q < 1

    def cubes(a, b, A, B):
        # Lower endpoints for increasing factors, upper for decreasing.
        return (18*a**3/((1+4*A)*(A+B))**2,
                9*b/(8*(A+B)**2), 9/((1+4*A)*(5-4*a))**2)

    lower, upper = cubes(p, q, P, Q), cubes(P, Q, p, q)
    for i, (a, b) in enumerate(zip(lower, upper)):
        assert F(LOW[i], SCALE)**3 < a < b < F(HIGH[i], SCALE)**3

    # Each vector is nine times (u^3, v^3, w^3) before normalizing the face.
    contacts = {0: ((1+4*p, 4*q, 2*(2-P-Q)), (1+4*P, 4*Q, 2*(2-p-q))),
                2: ((5-4*P, 4*(1-Q), 2*(p+q)), (5-4*p, 4*(1-q), 2*(P+Q)))}
    return contacts, lower, upper


def polynomial(a, b, c):
    """Coefficients of SCALE^3 F, indexed by exponents of u, v, w."""
    d = SCALE**3
    return {(6, 0, 0): d-2*a**3-c**3, (0, 6, 0): d-2*b**3,
            (0, 0, 6): 4*d-8*(a**3+b**3),
            (3, 3, 0): 2*d, (3, 0, 3): 4*d, (0, 3, 3): 4*d,
            (4, 2, 0): -6*a*a*b, (2, 4, 0): -6*a*b*b,
            (4, 0, 2): -6*c*c*a, (2, 0, 4): -12*c*a*a}


def bernstein(face, box, orders, weights):
    """Return degree (6,6) coefficients of an original-coordinate derivative.

    Fix the face variable to one. Map the unit square onto the dyadic box
    with lower corner (X/H,Y/H) and side 1/H. The common positive factor
    3600*SCALE^3*H^6 is the same for all three Hessian entries.
    """
    i, j = [k for k in range(3) if k != face]
    X, Y, H = box
    r, s = orders
    out = [0]*49

    def line(power, shift):
        # 60 is a common multiple of all binomial(6,h).
        return [sum(comb(power, h)*shift**(power-h)*comb(k, h)*(60//comb(6, h))
                    for h in range(min(power, k)+1)) for k in range(7)]

    for exponents, coefficient in polynomial(*weights).items():
        a, b = exponents[i], exponents[j]
        if a < r or b < s:
            continue
        for k in range(r):
            coefficient *= a-k
        for k in range(s):
            coefficient *= b-k
        a, b = a-r, b-s
        coefficient *= H**(6-a-b)
        xs, ys = line(a, X), line(b, Y)
        for k, x in enumerate(xs):
            for l, y in enumerate(ys):
                out[7*k+l] += coefficient*x*y
    return out


def cover(face, contacts):
    i, j = [k for k in range(3) if k != face]
    stack, positive, local = [(0, 0, 1)], [], []
    while stack:
        box = stack.pop()
        X, Y, H = box
        assert H <= 2**18
        if min(bernstein(face, box, (0, 0), HIGH)) > 0:
            positive.append(box)
            continue
        if face in contacts:
            lower, upper = contacts[face]

            def inside(origin, k):
                return (origin**3*upper[face] < lower[k]*H**3 and
                        upper[k]*H**3 < (origin+1)**3*lower[face])

            if inside(X, i) and inside(Y, j):
                xx = min(bernstein(face, box, (2, 0), HIGH))
                yy = min(bernstein(face, box, (0, 2), HIGH))
                xy = max(abs(z) for end in (LOW, HIGH)
                         for z in bernstein(face, box, (1, 1), end))
                if xx > 0 and xx*yy > xy*xy:
                    # Verify the outward-rounded derivative bounds in Appendix A.
                    pure_x, pure_y, mixed = {0: (2170, 1240, 1120), 2: (3480, 210, 76)}[face]
                    divisor = 3600*SCALE**3*H**6
                    assert 1000*xx >= pure_x*divisor and 1000*yy >= pure_y*divisor
                    assert 1000*xy <= mixed*divisor and pure_x*pure_y > mixed**2
                    local.append(box)
                    continue
        stack.extend((2*X+a, 2*Y+b, 2*H) for a, b in product((0, 1), repeat=2))
    assert sum(F(1, H**2) for _, _, H in positive+local) == 1
    return len(positive), max(H.bit_length()-1 for _, _, H in positive), local


def certify():
    contacts, lower, upper = enclosures()
    expected = [(15, 5, [(14, 2, 16)]), (7, 2, []), (48, 14, [(81, 3, 128)])]
    for face, reference in enumerate(expected):
        result = cover(face, contacts)
        assert result == reference
        print("Bridge face", face, "positive boxes, depth, contact", *result)
    return lower, upper


if __name__ == "__main__":
    certify()
