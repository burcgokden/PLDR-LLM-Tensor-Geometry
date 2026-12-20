"""Exhaust dimension two over F₂, including every subspace of each tensor product."""
from itertools import product

import numpy as np


def require(ok, label):
    if not ok:
        raise ValueError(label)


def extend(space, vector):
    return space | frozenset(x ^ vector for x in space)


def spans(n):
    bases = {frozenset([0]): ()}
    for bit in range(1, 2**n):
        for space, basis in list(bases.items()):
            bases.setdefault(extend(space, bit), basis+(bit,))
    return bases


def tables(n):
    bases = spans(n)
    index = {s:i for i, s in enumerate(bases)}
    join = np.array([[index[extend(s, x)] for x in range(2**n)] for s in bases], dtype=np.uint8)
    dims = np.array([len(b) for b in bases.values()], dtype=np.uint8)
    return list(bases.values())[1:], join, dims


def expansion(cols, n):
    # cols[map,slice,j] encodes the image of e_j as a bit vector.
    bases, join, dims = tables(n)
    images = [np.bitwise_xor.reduce(cols[:, :, [i for i in range(n) if x >> i & 1]],
                                    axis=2, initial=0) for x in range(2**n)]
    ratio = np.full(len(cols), n*12)
    for basis in bases:
        state = np.zeros(len(cols), dtype=np.uint8)
        for x in basis:
            for scale in images[x].T:
                state = join[state,scale]
        ratio = np.minimum(ratio, dims[state]*(12//len(basis)))
    return ratio


def tensor(x, y):
    return sum(((x >> i & 1) & (y >> j & 1)) << (2*i+j) for i,j in product(range(2),repeat=2))


def two_labels(f):
    # Every row of blocks is selected independently in span(F₀,F₁).
    opts = [(0,0),tuple(f[0]),tuple(f[1]),tuple(f[0]^f[1])]
    rows = [(a[0] | b[0]<<2, a[1] | b[1]<<2) for a,b in product(opts, repeat=2)]
    for a,b in rows:
        if a and b and a != b:
            line = {a,b,a^b}
            if any(c and d and c != d and line.isdisjoint((c,d,c^d)) for c,d in rows):
                return True
    return False


def main():
    maps = np.array(list(product(range(4), repeat=4)), dtype=np.uint8).reshape(-1,2,2)
    gamma = expansion(maps,2)
    require(dict(zip(*np.unique(gamma, return_counts=True))) == {0:46,6:18,12:192},
            'dict(zip(*np.unique(gamma, return_counts=True))) == {0:46,6:18,12:192}')
    # Transposing each 2 by 2 slice puts the rank test in row coordinates.
    transpose = np.array([[sum((col >> r & 1) << i for i,col in enumerate(s))
                           for r in range(2)] for s in maps.reshape(-1,2)]).reshape(-1,2,2)
    require(np.array_equal([two_labels(f) for f in transpose], gamma == 12),
            'np.array_equal([two_labels(f) for f in transpose], gamma == 12)')
    # At g=1/2 four labels suffice by reading both slices for each first coordinate.
    # Their vertical stack is injective exactly when no nonzero vector is killed.
    require(all(all(any(s[j] for s in f) for j in range(2)) and
               any(s[0] != s[1] for s in f) for f in maps[gamma == 6]),
            'all(all(any(s[j] for s in f) for j in range(2)) and any(s[0] != s[1] for s in f) for f in maps[gamma == 6])')
    cols = np.empty((256,256,4,4), dtype=np.uint8)
    for a,b,i,j in product(range(2), repeat=4):
        cols[:,:,2*a+b,2*i+j] = tensor(maps[:,None,a,i],maps[None,:,b,j])
    require(len(spans(4))-1 == 66,
            'len(spans(4))-1 == 66')
    both = expansion(cols.reshape(-1,4,4),4).reshape(256,256)
    require(np.array_equal(12*both, np.outer(gamma,gamma)),
            'np.array_equal(12*both, np.outer(gamma,gamma))')
    print("256 binary maps, 46 infeasible, 18 need four labels, 192 need two")
    print("65,536 ordered products, expansion checked on all 66 nonzero subspaces")


if __name__ == "__main__":
    main()


def doubled_slice():
    # A word containing k second slices has multiplier 2^k. In characteristic
    # two exactly the all-first word survives. It carries an unchanged copy of y.
    for n in range(1, 8):
        words = list(product(range(2), repeat=n))
        factors = [2**sum(word) for word in words]
        require(sum(x % 2 for x in factors) == 1, "one surviving slice")
        require(all(x != 0 for x in factors), "rational diagonal invertible")
        y = np.arange(2**n)
        x = np.arange(1, 1+len(words))
        out = np.zeros((len(words), len(y)), dtype=int)
        for index, value in enumerate(x):
            out[index] += factors[0]*value*y
        require(np.array_equal(out, np.outer(x, y)), "integral word routing")
    print("Doubled slice over Q and modulo two, powers one through seven")


if __name__ == "__main__":
    doubled_slice()
