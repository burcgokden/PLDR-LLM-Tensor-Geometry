"""Small biased-decoder witness for Section 4.

Compare a direct four-call log-probability difference with the differential
of the metric and decoder. All nine metric normalizations have floor one.
"""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from math import sqrt

import numpy as np
from scipy.linalg import null_space, svdvals
from scipy.special import expit

d, nu, model_width = 4, 2, 16
I = np.eye(d)
E = np.ones((d, d))/d
C = I-E
K = np.vstack([np.zeros((nu+d, d)), I, np.zeros((1, d))])
V = K.copy()
W = np.vstack((I, -I, np.zeros((1, d))))/sqrt(2)


def soft(z):
    e = np.exp(z-np.max(z))
    return e/np.sum(e)


def psi(z):
    return z*z/(1+np.exp(-z))


def normalize(x):
    y = x-x.mean(axis=-1, keepdims=True)
    return y/np.sqrt(1+(y*y).mean(axis=-1, keepdims=True))


def explicit(z, constant=False):
    """Perturb the first nu zero queries. Hold the final head fixed for the control."""
    vals = []
    for q in I:
        Q = np.zeros_like(K)
        Q[-1] = q
        Q[:nu] = z
        A = np.outer(q, q) if constant else Q.T@Q
        for _ in range(9):
            A = normalize(A)
        G = (psi(3+A)+1.e-9)-(psi(3.)+1.e-9)
        h = soft(q@G@K.T/sqrt(d))@V
        logits = W@h/sqrt(1+2*(1+h@h)/model_width)
        logp = np.log(soft(logits))
        vals.append(logp-logp.mean())
    return np.concatenate(vals)


def response(L, readout="untied", probe=1.):
    """Analytic derivative in a symmetric Gram direction, for each probe row."""
    out = []
    for q in I:
        u, v = q@C, q@L@C
        r = sqrt(1+9*(u@u)/d)
        z = 3+u/r
        sig = 1/(1+np.exp(-z))
        g = psi(z)-psi(3.)
        dg = (2*z*sig+z*z*sig*(1-sig))*(v/r-u*(9/d)*(u@v)/r**3)
        p = soft(g@K.T/sqrt(d))
        h = p@V
        dh = dg@K.T@(np.diag(p)-np.outer(p, p))@V/sqrt(d)
        # Two radial normalizations on orthogonal probe and value spaces.
        r0 = sqrt(1+2*(probe**2+h@h)/model_width)
        radial = (2/model_width)*(h@dh)/r0**3
        values = dh/r0-radial*h
        if readout == "untied":
            out.append(W@values)
        else:
            # A tied vocabulary reads the keys, probes and zero embedding.
            # In the disjoint placement only the probe's radial change survives.
            keys = values if readout == "keys" else np.zeros_like(values)
            logits = np.r_[keys, -probe*q*radial, 0.]
            out.append(logits-logits.mean())
    return np.concatenate(out)


def earlier_layer():
    """A nonzero residual feed-forward map before the final projections.

    Unit-gain layer normalization preserves the centered token directions.
    Use a constant unit gate and an identity value map in the earlier
    feed-forward branch. A scalar projection restores the token table.
    """
    centered = null_space(np.ones((1, model_width)))[:, :2*d].T
    tokens = np.vstack([np.zeros(model_width), centered])
    hidden = normalize(tokens)
    gate = np.ones_like(hidden)
    silu = gate/(1+np.exp(-gate))
    value = hidden
    output = np.eye(model_width)*(1+np.exp(-1.))
    branch = (silu*value)@output
    np.testing.assert_allclose(branch, hidden, atol=1.e-15)
    residual = normalize(hidden+branch)
    scale = np.linalg.norm(residual[1])
    assert scale > 0
    np.testing.assert_allclose(residual/scale, tokens, atol=1.e-14, rtol=1.e-13)
    return scale


def patterned_panel(width, amplitude=.1):
    """Compute the finite-amplitude response in the cyclic construction.

    Gaussian rows are normalized and checked on every selected submatrix.
    The output is expressed in the isometric value coordinates. Dividing
    by amplitude keeps a finite, injective limit at small positive amplitude.
    """
    k = width//2 + 1
    i, j = np.triu_indices(width)
    scale = np.where(i == j, 1., sqrt(2.))
    # Householder coordinates for symmetric matrices orthogonal to E.
    z = scale/width
    z[0] -= 1
    z /= np.linalg.norm(z)
    basis = np.eye(len(i))[1:] - 2*z[1:, None]*z
    slices = np.zeros((len(i)-1, width, width))
    slices[:, i, j] = slices[:, j, i] = basis/scale
    centered = slices - slices.mean(-1, keepdims=True)

    index = np.arange(width)
    bias = ((index[:, None]-index-1) % width < k).astype(float)
    probes = np.random.default_rng(1000+width).normal(size=(k, width))
    probes /= np.linalg.norm(probes, axis=1)[:, None]
    assert all(svdvals(probes[:, col > 0])[-1] > 1e-6 for col in bias.T)
    blocks = []
    for q in amplitude*probes:
        # Nine unit-floor normalizations of the centered Gram compose to x/f.
        x = np.outer(q, q-q.mean())
        f = np.sqrt(1 + 9*(x*x).mean(1, keepdims=True))
        u = bias+x/f
        sig = expit(u)
        operator = u*u*sig-bias*bias*expit(bias)
        derivative = 2*u*sig+u*u*sig*(1-sig)
        direct = q[:, None]*derivative/f
        radial = 9*direct*x/(width*f*f)
        change = np.einsum("ij,nij->nj", direct, centered, optimize=True)
        change -= np.einsum("nij,ij->ni", centered, x, optimize=True) @ radial
        # The d nonzero keys have matching unit values. The rest have score zero.
        scores = (q @ operator)/sqrt(width)
        prob = np.exp(scores)/(np.exp(scores).sum()+width+nu+1)
        dh = change @ (np.diag(prob)-np.outer(prob, prob))/sqrt(width)
        # Two more unit-floor normalizations, with a unit orthogonal residual.
        size = 4*width
        w = sqrt(1 + 2*(1+prob@prob)/size)
        out = dh/w - 2*np.outer(dh@prob, prob)/(size*w**3)
        blocks.append(out.T/amplitude)

    jac = np.vstack(blocks)
    sing, fewer = svdvals(jac), svdvals(jac[:-width])
    rank = np.count_nonzero(sing > 1e-10*sing[0])
    short_rank = np.count_nonzero(fewer > 1e-10*fewer[0])
    assert rank == width*(width+1)//2-1
    assert short_rank <= (k-1)*width < rank
    if width == 64:
        assert short_rank == 2048
        np.testing.assert_allclose(sing[[-1, 0]], [3.33e-7, 1.66e-3], rtol=.004, atol=0)
    print("cyclic width", width, "calls", k, "rank", rank, "min/max", sing[-1], sing[0],
          "rank with one fewer call", short_rank)


def tied_stream(width, amplitude=.1, *, signed=False):
    """Nested prefixes with tied embeddings and binary exponents at fixed projections."""
    d = width
    k = d//2+1
    i, j = np.triu_indices(d)
    scale = np.where(i == j, 1., sqrt(2.))
    z = scale/d
    z[0] -= 1
    z /= np.linalg.norm(z)
    basis = np.eye(len(i))[1:] - 2*z[1:, None]*z
    L = np.zeros((len(i)-1, d, d))
    L[:, i, j] = L[:, j, i] = basis/scale
    LC = L - L.mean(-1, keepdims=True)
    idx = np.arange(d)
    B = (idx[:, None]-idx-1) % d < k
    if signed:
        if d % 2:
            raise ValueError("Signed block probes require even width")
        # Consecutive windows repeat one residue with opposite signs.
        t = d//2
        V = np.vstack([np.tile(np.eye(t), (1, 2)), np.repeat([1., -1.], t)])
        for start in range(d):
            assert np.linalg.matrix_rank(V[:, (start+np.arange(k)) % d]) == k
    else:
        V = np.vander(np.linspace(-1., 1., d), k, increasing=True).T
    V /= np.linalg.norm(V, axis=1)[:, None]
    gram, blocks = np.zeros((d,d)), []
    for p,q in enumerate(amplitude*V):
        gram += np.outer(q,q)
        x = gram - gram.mean(-1, keepdims=True)
        # Nine radial maps and a shift of one in the last normalization.
        a = np.sqrt(1 + 9*(x*x).mean(-1, keepdims=True))
        A = 1+x/a
        dA = LC/a - (9/d)*x*(x*LC).sum(-1, keepdims=True)/a**3
        s = expit(A)
        G = np.where(B, A*A*s+1.e-9, 1.)
        dG = dA*(B*A*s*(2+A*(1-s)))
        weights = np.exp(q@G/sqrt(d))
        h = weights/(weights.sum()+nu+p+1)
        dh = (q@dG) @ (np.diag(h)-np.outer(h,h))/sqrt(d)
        # Tied readout in key and probe directions, padded with zero symbols.
        y = np.zeros(2*d+1)
        y[:d], y[d+p] = h, 1.
        dy = np.zeros((len(L),len(y)))
        dy[:,:d] = dh
        m = 4*d
        w = sqrt(1+2*(y@y)/m)
        out = dy/w - 2*np.outer(dy@y,y)/(m*w**3)
        blocks.append((out-out.mean(1,keepdims=True)).T)
    singular = svdvals(np.vstack(blocks))
    rank = np.count_nonzero(singular > 1e-10*singular[0])
    assert rank == d*(d+1)//2-1
    ratio = singular[-1]/singular[0]
    print("Tied nested panel", "signed" if signed else "Vandermonde", d, k,
          "rank", rank, "relative minimum", ratio)
    if signed and d == 64 and amplitude == .1:
        np.testing.assert_allclose(ratio, .00035345, rtol=2.e-5, atol=0.)


def short_panel(d, tied):
    """Width 2d with signed probes and a single known null direction."""
    t = d//2
    k = t+1
    V = np.zeros((k, d))
    V[:-1, :2*t] = np.tile(np.eye(t), (1, 2))
    V[-1, :] = 1
    V[-1, t:2*t] = -1
    V /= np.linalg.norm(V, axis=1)[:, None]
    i = np.arange(d)
    sel = ((i[:, None]-i-1) % d) < k
    low = min(svdvals(V[:, s])[-1] for s in sel.T)
    assert abs(low**2-1/(d if d % 2 == 0 else 2*d)) < 1.e-12
    # Full symmetric space, keep the null direction in the matrix.
    r, c = np.triu_indices(d)
    z = np.arange(len(c))
    L = np.zeros((len(c), d, d))
    L[z, r, c] = L[z, c, r] = np.where(r == c, 1, 1/np.sqrt(2))
    R = L-L.mean(2, keepdims=True)
    G = np.zeros((d, d))
    out = []
    for a, q in enumerate(.1*V):
        G = (G if tied else 0)+np.outer(q, q)
        x = G-G.mean(1, keepdims=True)
        f = np.sqrt(1+9*(x*x).mean(1, keepdims=True))
        y = x/f+(1 if tied else sel)
        dy = (R-9*x*(x*R).mean(2, keepdims=True)/f**2)/f
        s = expit(y)
        op = np.where(sel, y*y*s+1e-9, 1) if tied else y*y*s-sel*expit(sel.astype(float))
        grad = dy*y*s*(2+y*(1-s))*(sel if tied else 1)
        v = np.exp(q@op/np.sqrt(d))
        p = v/(v.sum()+3+(a if tied else 0))
        dh = (q@grad)@(np.diag(p)-np.outer(p, p))/np.sqrt(d)
        # D_model=2d. Both families use the key subspace.
        w = np.sqrt(1+(1+p@p)/d)
        b = (dh@p)/(d*w**3)
        J = dh/w-b[:, None]*p
        if tied:
            Y = np.zeros((len(c), d+k+1))
            Y[:, :d] = J
            Y[:, d+a] = -b
            J = Y-Y.mean(1, keepdims=True)
        out.append(J.T)
    sig = svdvals(np.vstack(out))
    rank = np.count_nonzero(sig > sig[0]*1.e-10)
    assert rank == len(c)-1
    ratio = sig[-2]/sig[0]
    if d == 64:
        np.testing.assert_allclose(ratio, .00029962 if tied else .00013527,
                                   rtol=0., atol=5.e-9)
    print(d, "tied" if tied else "untied", rank, low, ratio, sig[-1]/sig[0])


def main():
    sym = np.array([np.outer(u, v) if i == j else
                    (np.outer(u, v)+np.outer(v, u))/sqrt(2)
                    for i, u in enumerate(I) for j, v in enumerate(I) if i <= j])
    basis = null_space(np.einsum("kij,ij->k", sym, E)[None, :])
    slices = np.einsum("ka,kij->aij", basis, sym)

    def jacobian(**kwargs):
        return np.column_stack([response(L, **kwargs) for L in slices])

    jac = jacobian()
    sing = np.linalg.svd(jac, compute_uv=False)
    print("singular values", sing, "null", np.linalg.norm(response(E)))
    assert np.linalg.matrix_rank(jac) == 9 and np.linalg.norm(response(E)) < 1.e-14
    X = np.zeros((nu, d))
    Y = X.copy()
    X[0, 0], Y[0, 1] = 1., 1.
    target = response((X.T@Y+Y.T@X)/2)
    for k in range(2, 13):
        t = 2.**-k

        def mixed(fixed):
            return ((explicit(t*(X+Y), fixed)-explicit(t*(X-Y), fixed))
                    -(explicit(t*(-X+Y), fixed)-explicit(-t*(X+Y), fixed)))/(8*t*t)

        error = np.linalg.norm(mixed(False)-target)/np.linalg.norm(target)
        print(k, "relative mixed error", error)
        if k in (4, 7, 10):
            assert error < 1.3*t*t
        assert np.linalg.norm(mixed(True)) == 0
        np.testing.assert_array_equal(explicit(t*X), explicit(-t*X))

    units = np.eye(nu*d).reshape((-1, nu, d))
    H = np.column_stack([response((x.T@y+y.T@x)/2) for x in units for y in units])
    np.testing.assert_allclose(H@H.T, nu*jac@jac.T, atol=1.e-14, rtol=1.e-12)
    ranks = [int(np.linalg.matrix_rank(jac[:j*len(W)])) for j in range(1, d+1)]
    print("ranks for nested probe panels", ranks)
    assert ranks == [3, 6, 8, 9]
    tied = [int(np.linalg.matrix_rank(jacobian(readout=space, probe=1.3)))
            for space in ("disjoint", "keys")]
    print("tied readout, disjoint and visible value spaces", tied)
    assert tied == [4, 9]
    scale = earlier_layer()
    assert np.linalg.matrix_rank(jacobian(probe=scale)) == 9
    print("active earlier branch, residual norm", scale, "rank 9")


if __name__ == "__main__":
    main()
    for width in range(3, 16, 2):
        patterned_panel(width)
        tied_stream(width)
    for width in (4, 6, 8, 16, 32, 64):
        patterned_panel(width)

    for width in (4, 6, 8, 12, 16):
        tied_stream(width)
    for width in (4, 6, 8, 12, 16, 32, 64):
        tied_stream(width, signed=True)
    for width in (3, 4, 5, 7, 8, 15, 16, 31, 32, 63, 64):
        for tied in (False, True):
            short_panel(width, tied)
