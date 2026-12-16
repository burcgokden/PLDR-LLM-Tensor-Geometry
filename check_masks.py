"""Finite controls for the three cuts and the masked-score rate bounds.

Construct the unit score tensor in singular coordinates. The collision
example tests local projections even when very large summands cancel.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, log2, prod
import numpy as np

from bridge_optimum import certify


def entropy(p):
    p = p[p > 0]
    return -p @ np.log2(p)


def components(pairs):
    """Return components as edge lists, keeping row and column labels distinct."""
    adjacent = {}
    for i,j in pairs:
        adjacent.setdefault((0,i),set()).add((1,j))
        adjacent.setdefault((1,j),set()).add((0,i))
    while adjacent:
        pending = {next(iter(adjacent))}
        edges = []
        while pending:
            vertex = pending.pop()
            side,i = vertex
            neighbors = adjacent.pop(vertex)
            if side == 0:
                edges.extend((i,j) for _,j in neighbors)
            pending.update(x for x in neighbors if x in adjacent)
        yield edges


def gap_given_component(pairs):
    groups = list(components(pairs))
    weights = np.array(list(map(len,groups)))/len(pairs)
    conditional = 0.
    for weight, edges in zip(weights,groups):
        i,j = zip(*edges)
        conditional += weight*(entropy(np.bincount(i)/len(edges))
                               +entropy(np.bincount(j)/len(edges))-np.log2(len(edges)))
    return entropy(weights), conditional


def component_checks():
    """Test the equality condition of Theorem A.2 for a uniform edge law."""
    # The two row rectangles share key 1, so the missing corner matters.
    shared = [(1, 1), (2, 1), (2, 2)]
    separate = [(1, 1), (1, 2), (2, 3), (3, 3)]
    np.testing.assert_allclose(gap_given_component(shared), [0, log2(3)-4/3],
                               atol=1e-13, rtol=0)
    np.testing.assert_allclose(gap_given_component(separate), [1, 0],
                               atol=1e-13, rtol=0)

    # Use the active vertices of each component, including one-edge components.
    # Compare exact cross products with the entropy calculation on every mask.
    cells = list(product(range(3), repeat=2))
    count = 0
    for bits in range(1, 1 << len(cells)):
        edges = [pair for k, pair in enumerate(cells) if bits & (1 << k)]
        groups = list(components(edges))
        assert sorted(e for group in groups for e in group) == edges
        complete = True
        for group in groups:
            left, right = map(Counter, zip(*group))
            rectangular = len(group) == len(left)*len(right)
            independent = all(len(group)*int((i, j) in group) == left[i]*right[j]
                              for i, j in product(left, right))
            assert rectangular == independent
            complete &= rectangular
        conditional = gap_given_component(edges)[1]
        if complete:
            assert abs(conditional) < 1e-13
            count += 1
        else:
            assert conditional > 1e-13
    assert count == 127
    print(count, "of 511 nonempty 3 by 3 masks have complete bipartite components.")


def controls(name, pairs, p):
    a, b = map(np.array, zip(*pairs))
    rows, cols = max(a)+1, max(b)+1
    X = np.zeros((rows, len(p), cols, len(p), len(pairs)))
    for k, (i, j) in enumerate(pairs):
        X[i, :, j, :, k] = np.diag(np.sqrt(p/len(pairs)))
    X = X.reshape(rows*len(p), cols*len(p), len(pairs))
    u = np.bincount(a)/len(a)
    v = np.bincount(b)/len(b)
    q = [np.kron(u, p), np.kron(v, p), np.ones(len(a))/len(a)]
    for axis, marginal in enumerate(q):
        flat = np.moveaxis(X, axis, 0).reshape(len(marginal), -1)
        np.testing.assert_allclose(flat @ flat.T, np.diag(marginal), atol=1e-15)
    h = np.array(list(map(entropy, q)))
    gap = entropy(u)+entropy(v)-np.log2(len(a))
    common, conditional = gap_given_component(pairs)
    assert conditional > -1e-12
    np.testing.assert_allclose(gap, common+conditional, atol=1e-13)
    if name in ('dense', 'diagonal', 'rectangles'):
        assert abs(conditional) < 1e-13
    if name == 'causal':
        assert common == 0
    if name == 'disconnected':
        np.testing.assert_allclose([gap/2, conditional/2], [.625815, .125815], atol=5e-7)
    for alpha in (np.ones(3)/2, np.array([1., 1., 0.]), np.array([.3, .4, .7])):
        left = alpha@h
        right = ((alpha[0]+alpha[1])*entropy(p)
                 +(alpha[0]+alpha[2])*entropy(u)+(alpha[1]+alpha[2])*entropy(v))
        np.testing.assert_allclose(right-left, alpha[2]*gap, atol=1e-13)
        refined = ((alpha[0]+alpha[1])*entropy(p) + sum(alpha)*common
                   +(alpha[0]+alpha[2])*(entropy(u)-common)
                   +(alpha[1]+alpha[2])*(entropy(v)-common))
        np.testing.assert_allclose(right-refined, alpha[2]*common, atol=1e-13)
        np.testing.assert_allclose(refined-left, alpha[2]*conditional, atol=1e-13)
        if name == 'dense' or alpha[2] == 0:
            np.testing.assert_allclose(right, left)
        if name == 'diagonal':
            np.testing.assert_allclose(gap, np.log2(len(a)))
    if name == 'dense' and p[0] == .5:
        # Uniform product support gives exactly zero information variance.
        for marginal in q:
            assert np.ptp(marginal) == 0

    # Two opposite multiples at each cut share that site's support.
    # Projecting onto its complement removes both before the sum is formed.
    rng = np.random.default_rng(110)
    projections = []
    bound = 0.
    terms = []
    for axis, n in enumerate(X.shape):
        v = rng.normal(size=n)
        v /= np.linalg.norm(v)
        projections.append(np.eye(n)-np.outer(v, v))
        bound += max(q[axis])
        other = rng.normal(size=X.shape[:axis]+X.shape[axis+1:])
        t = np.moveaxis(np.multiply.outer(v, other), 0, axis)
        terms.extend([2**12*t, -(2**12-1)*t])

    def project(Z):
        return np.einsum('ia,jb,kc,abc->ijk', *projections, Z, optimize=True)
    for t in terms:
        assert np.linalg.norm(project(t)) < 1e-9
    retained = np.linalg.norm(project(X))**2
    assert retained >= 1.-bound-1e-12
    assert np.linalg.norm(X-sum(terms))**2 >= retained-1e-10
    print(name, 'feature law', p, 'entropies', h, 'equilateral gaps', gap/2, conditional/2)


def count_product(items):
    """Product of multiplicity raised to itself over nonempty classes."""
    return prod(n**n for n in Counter(items).values())


def bridge_bound(edges):
    """Upper bound on 2^(18 saving) from separate maxima for each class size."""
    def degree_product(block):
        return count_product((side, x) for edge in block for side, x in enumerate(edge))

    left, right, bridge = edges[:4], edges[4:8], edges[8:]
    # A new endpoint on the other side contributes a factor of one.
    def local(extra):
        return [max(degree_product(list(b) + extra) for b in combinations(left, k))
                for k in range(5)]

    u, v = local([]), local(bridge)
    assert u == [1, 1, 4, 16, 256] and v == [1, 4, 27, 108, 1728]
    maxima, bounds = [1], [Fraction(1)]
    for k in range(1, 10):
        m = max(t[i]*t[j] for c, t in enumerate((u, v))
                for i, j in product(range(5), repeat=2) if i+j+c == k)
        assert m == max(degree_product(b) for b in combinations(edges, k))
        maxima.append(m)
        bounds.append(max(Fraction(maxima[j]**2, j**j)*bounds[k-j] for j in range(1, k+1)))
    assert bounds[9] == Fraction(degree_product(left)**2, 4**4) * Fraction(
        degree_product(right + bridge)**2, 5**5)
    return Fraction(9**9, degree_product(edges)**2) * bounds[9]


def two_edge_labels():
    """Check all 81 ordered pairs in (A.4) by exact degree counts."""
    edges = list(product((1, 2), repeat=2)) + list(product((3, 4), repeat=2)) + [(1, 3)]

    def saving_power(n, labels):
        # Return 2^(2 * 9^n * n * saving per edge) for a deterministic label.
        words = list(product(edges, repeat=n))
        left, right = zip(*(tuple(zip(*w)) for w in words))

        def encode(w):
            return next(u for u in labels if all(e == (1, 3) or int(e[0] > 2) == b
                                                  for e, b in zip(w, u, strict=True)))

        code = [encode(w) for w in words]
        q = count_product(zip(left, code)) * count_product(zip(right, code))
        base = count_product(left) * count_product(right)
        m = len(words)
        return Counter(code), Fraction(m**m * q**2, base**2 * count_product(code))

    _, one = saving_power(1, [(0,), (1,)])
    sizes, pair = saving_power(2, [(0, 0), (1, 1), (0, 1), (1, 0)])
    _, repeat = saving_power(2, [(0, 0), (0, 1), (1, 0), (1, 1)])
    assert sizes == {(0, 0): 25, (1, 1): 24, (0, 1): 16, (1, 0): 16}
    assert one == Fraction(531441, 50000)
    assert repeat == one**18
    assert pair / repeat == Fraction(3125, 2916)**8 > 1
    print("Bits per edge for single and paired encoders", log2(one) / 18, log2(pair) / 324)


def edge_labels():
    """Entropy and multiplicity checks for a connected mask with a bridge."""
    pairs = list(product(range(2), repeat=2)) + list(product(range(2,4), repeat=2)) + [(0,2)]
    assert len(list(components(pairs))) == 1
    x,y = np.array(pairs).T

    def h(*columns):
        counts = np.unique(np.stack(columns, axis=1), axis=0, return_counts=True)[1]
        return entropy(counts/len(pairs))

    for u in (np.zeros_like(x), x//2, (x+y)%2, np.arange(len(x))):
        # Pad-free one-letter version. The output tests both mask and label.
        decoded = []
        for label in np.unique(u):
            for edge in product(np.unique(x[u == label]), np.unique(y[u == label])):
                if edge in pairs and u[pairs.index(edge)] == label:
                    decoded.append(edge)
        assert sorted(decoded) == sorted(pairs)
        hx, hy, hu, hxy = h(x), h(y), h(u), h(x,y)
        x_u, y_u = h(x,u)-hu, h(y,u)-hu
        cond = x_u + y_u - (hxy-hu)
        for A,B,C in ((.5,.5,.5), (.3,.4,.7), (1.,1.,0.)):
            a,b,w = A+C,B+C,A+B+C
            upper = w*hu+a*x_u+b*y_u
            lower = A*hx+B*hy+C*hxy
            gap = A*(h(x,u)-hx)+B*(h(y,u)-hy)+C*cond
            assert gap >= -1.e-13
            np.testing.assert_allclose(upper-lower, gap, atol=1.e-13)
        if np.array_equal(u,x//2):
            saving = hx+hy - (1.5*hu+x_u+y_u)
            expected = entropy(np.array([5/9,4/9]))/2 - entropy(np.array([1/3,2/3]))/3
            np.testing.assert_allclose(saving, expected, atol=1.e-13)
            print("Connected bridge, equilateral saving", saving)


    # Enumerate each deterministic partition once by order of first appearance.
    def labels(prefix=(0,)):
        if len(prefix) == len(pairs):
            yield prefix
        else:
            for label in range(max(prefix)+2):
                yield from labels(prefix + (label,))

    def bits(seq):
        return sum(n/9 * log2(9/n) for n in Counter(seq).values())

    # Evaluate the exponentiated saving from the label and joint counts.
    # This comparison uses no logarithms or floating-point thresholds.
    fixed = (count_product(x) * count_product(y))**2
    exact = [Fraction(9**9 * (count_product(zip(u, x)) * count_product(zip(u, y)))**2,
                      fixed * count_product(u)) for u in labels()]
    optimum = max(exact)
    assert len(exact) == 21147 and exact.count(optimum) == 2
    fair = Fraction(5**10, 3**12)
    assert bridge_bound(pairs) == optimum == Fraction(531441, 50000) < fair
    print("2^(18 saving), best deterministic and fair bridge", optimum, fair)

    reductions = [hx + hy + .5*bits(u) - bits(zip(u, x)) - bits(zip(u, y))
                  for u in labels()]
    assert len(reductions) == 21147
    np.testing.assert_allclose(max(reductions), saving, atol=1.e-13, rtol=0.)

    # Each internal edge has mass 2/18 on its block. The bridge has mass
    # 1/18 on each label. Compute the joint entropies directly.
    i, j = np.repeat(x, 2), np.repeat(y, 2)
    u = i//2
    u[-1] = 1
    def joint(*columns):
        return entropy(np.unique(np.stack(columns, axis=1), axis=0, return_counts=True)[1]/18)

    # For the 18 equiprobable rows, exponent 36 clears the halves in
    # h(I)+h(J)-3/2 I(U;I,J)-h(I|U)-h(J|U). Recover the fair split exactly.
    random_ratio = Fraction(
        18**18 * (count_product(zip(i, u)) * count_product(zip(j, u)))**2
        * count_product(zip(i, j))**3,
        (count_product(i) * count_product(j))**2 * count_product(u)
        * count_product(zip(i, j, u))**3)
    assert random_ratio == fair**2
    common = joint(u) + hxy - joint(i, j, u)
    left, right = joint(i, u) - joint(u), joint(j, u) - joint(u)
    # Tension coordinates, computed independently from the joint entropies.
    z = joint(i, j, u) - joint(u)
    terms = np.array([joint(i, u) + hxy - joint(i, j, u) - hx,
                      joint(j, u) + hxy - joint(i, j, u) - hy, left + right - z])
    assert min(terms) >= 0
    for A, B, C in ((.5, .5, .5), (.3, .4, .7), (1., 1., 0.)):
        rate = (A+B+C)*common + (A+C)*left + (B+C)*right
        gap = rate - (A*hx + B*hy + C*hxy)
        np.testing.assert_allclose(gap, terms @ [A, B, C], atol=1.e-13, rtol=0.)
    saving_random = hx + hy - 1.5*common - left - right
    binary = entropy(np.array([1/6, 5/6]))
    np.testing.assert_allclose([common, joint(i,u)-hx, joint(j,u)-hy, saving_random],
                               [8/9, binary/3, binary/3, 2*(1-binary)/3],
                               atol=1.e-13, rtol=0.)
    np.testing.assert_allclose([log2(optimum)/18, log2(fair)/18],
                               [max(reductions), saving_random], atol=1.e-13, rtol=0.)
    assert saving_random > max(reductions)
    print(len(reductions), "partitions, best saving", max(reductions),
          "fair bridge saving", saving_random)


# Common scale and weights for the posterior inequality in Appendix A.
LABEL_WEIGHTS = (10**10, 5637932958, 6575775558, 6954683601)


def split_face(coefficients):
    """Bisect a degree-six Bernstein patch along its first axis.

    At level s the sums below are 2^s times the usual averages. Use one
    common positive factor of 2^6 on all child coefficients to avoid division.
    """
    level = coefficients
    low, high = [], []
    for s in range(7):
        low.append((2**(6-s))*level[0])
        high.append((2**(6-s))*level[-1])
        level = level[1:] + level[:-1]
    return np.array(low), np.array(high[::-1])


def subdivide(coefficients, depth=0):
    if coefficients.min() >= 0:
        return 1, depth
    assert depth < 16
    children = [subdivide(y.T, depth+1) for x in split_face(coefficients)
                for y in split_face(x.T)]
    return sum(count for count, _ in children), max(h for _, h in children)


def bernstein():
    """Prove nonnegativity on each face of the normalized nonnegative octant."""
    D, a, b, c = LABEL_WEIGHTS
    # Each monomial is (coefficient, exponent of u, exponent of v, exponent of w).
    terms = [(D**3, [(1, 3, 0, 0), (1, 0, 3, 0), (2, 0, 0, 3)], 2),
             (-2, [(a, 2, 0, 0), (b, 0, 2, 0)], 3),
             (-1, [(c, 2, 0, 0), (2*a, 0, 0, 2)], 3),
             (-8, [(b, 0, 0, 2)], 3)]
    polynomial = Counter()
    for scale, summands, power in terms:
        for monomials in product(summands, repeat=power):
            factors, *exponents = zip(*monomials)
            polynomial[tuple(map(sum, exponents))] += scale*prod(factors)
    for face, expected in enumerate([(67, 14), (7, 2), (67, 14)]):
        coefficients = np.zeros((7, 7), dtype=object)
        for exponents, value in polynomial.items():
            i, j = exponents[(face+1) % 3], exponents[(face+2) % 3]
            # 60 is a common multiple of every binomial coefficient of order 6.
            denominator = comb(6, i)*comb(6, j)
            assert 3600 % denominator == 0
            for h, k in product(range(i, 7), range(j, 7)):
                coefficients[h, k] += (3600//denominator)*value*comb(h, i)*comb(k, j)
        result = subdivide(coefficients)
        print("Bernstein face", face, "leaves and maximum depth", result)
        assert result == expected


def check_incidence(p, q):
    """Evaluate the joint law before collecting the entropy coefficients."""
    edges = [(i, j) for i, j in product(range(4), repeat=2)
             if i//2 == j//2 or (i, j) == (0, 2)]
    half = Fraction(1, 2)
    A, B = (2*p+half)/3, (p+q)/2
    law = {}
    for i, j in edges:
        own = half if (i, j) == (0, 2) else p if i == 0 or j == 2 else q
        law[i, j, i//2] = own/9
        law[i, j, 1-i//2] = (1-own)/9
    assert sum(x for (*_, k), x in law.items() if k == 0) == half
    for side, expected in enumerate(([A, q, B, B], [B, B, A, q])):
        for v, target in enumerate(expected):
            masses = [sum(x for key, x in law.items() if key[side] == v and key[2] == k)
                      for k in range(2)]
            assert sum(masses) == Fraction(3 if v == (0, 2)[side] else 2, 9)
            assert masses[v//2]/sum(masses) == target


def label_bounds():
    """Enclose the nine-edge saving using rational bounds on logarithms."""
    F = Fraction
    D, a, b, c = LABEL_WEIGHTS

    def ln(x):
        z = (x-1)/(x+1)
        assert 0 <= z <= F(1, 3)
        value = sum(2*z**(2*i+1)/(2*i+1) for i in range(24))
        return value, value+2*z**49/(49*(1-z*z))

    def binary_log(x):
        exponent = x.numerator.bit_length()-x.denominator.bit_length()
        if x < F(2)**exponent:
            exponent -= 1
        low, high = ln(x/F(2)**exponent)
        low2, high2 = ln(F(2))
        return exponent+low/high2, exponent+high/low2

    def bound(items):
        low = high = F(0)
        for factor, x in items:
            ends = [factor*t for t in binary_log(F(x))]
            low += min(ends)
            high += max(ends)
        return low, high

    def entropy_terms(weight, p):
        return [(-weight*p, p), (-weight*(1-p), 1-p)]

    p, q = F(98909636957, 10**11), F(99996978418, 10**11)
    for pair in ((p, q), (F(1), F(1)), (F(1, 2), F(1, 2)), (F(3, 4), F(1, 4))):
        check_incidence(*pair)
    feasible = ([(F(2, 3), 2)] + entropy_terms(F(2, 3), p) + entropy_terms(F(2, 9), q)
                + entropy_terms(F(-2, 3), (2*p+F(1, 2))/3)
                + entropy_terms(F(-8, 9), (p+q)/2))
    posterior = [(F(1, 2), 9), (F(-2, 3), 3), (F(-4, 3), 2),
                 (F(-1, 6), F(a**4*b**4*c, D**9))]
    lower, upper = bound(feasible)[0], bound(posterior)[1]
    assert F("0.23666390824") < lower < upper < F("0.23666390836")
    print("Nine-edge saving, lower and upper bounds", float(lower), float(upper))

    # At the exact contacts equality holds. Work with weight cubes so the
    # logarithm has rational arguments, and reverse the endpoints for -log.
    low, high = certify()

    def optimum(cubes):
        x, y, z = cubes
        return bound(posterior[:-1]+[(F(-1, 18), x**4*y**4*z)])

    left, right = optimum(high)[0], optimum(low)[1]
    assert F("0.2366639082451") < left <= right < F("0.2366639082452")
    print("Optimal bridge saving in the stochastic construction", float(left), float(right))


if __name__ == "__main__":
    component_checks()
    bernstein()
    label_bounds()
    edge_labels()
    two_edge_labels()
    alphabet = range(4)
    masks = {
        'dense': list(product(alphabet, repeat=2)),
        'rectangles': list(product([0,1],[0,1]))+[(2,2),(2,3)],
        'diagonal': [(i, i) for i in alphabet],
        'disconnected': [(0, 0), (0, 1), (1, 1), (2, 2), (3, 2), (3, 3)],
        'causal': [(i, j) for i in alphabet for j in range(i+1)],
    }
    for key, mask in masks.items():
        for law in ([.9, .1], [.5, .5]):
            controls(key, mask, np.array(law))
