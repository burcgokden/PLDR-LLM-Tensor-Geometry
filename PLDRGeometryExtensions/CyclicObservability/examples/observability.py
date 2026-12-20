"""Check conventions on two fresh Gram evaluations and a fixed quadratic readout."""
import numpy as np
import math


def require(ok, label):
    if not ok:
        raise ValueError(label)


x = np.array([1.,-2.,3.,0.])
for raw in (x, x+17):
    logp = np.log(np.exp(raw)/sum(np.exp(raw)))
    centered = x-x.mean()
    require(np.allclose(centered,logp-logp.mean()),
            'np.allclose(centered,logp-logp.mean())')
    require(np.allclose(centered,(logp[:,None]-logp[None,:]).mean(axis=1)),
            'np.allclose(centered,(logp[:,None]-logp[None,:]).mean(axis=1))')
    differences = centered[:, None] - centered[None, :]
    require(np.isclose(np.sum(differences**2), 2*len(centered)*np.sum(centered**2)),
            "ordered log-odds squared norm")
    require(np.isclose(np.sqrt(np.mean(centered**2)),np.linalg.norm(centered)/2),
            'np.isclose(np.sqrt(np.mean(centered**2)),np.linalg.norm(centered)/2)')

q = np.eye(3)
require(not np.array_equal(q[:2].T@q[:2], q.T@q),
        'not np.array_equal(q[:2].T@q[:2], q.T@q)')
def gram(z):
    return z.T@z

a = np.array([[1,0,0],[0,0,0]])
for b in [a, np.array([[0,1,0],[0,0,0]])]:
    mixed = (gram(a+b)-gram(a-b))/2
    require(np.array_equal(mixed,a.T@b+b.T@a),
            'np.array_equal(mixed,a.T@b+b.T@a)')
    require(np.sum(mixed**2) == 4*np.sum((mixed/2)**2) > 0,
            'np.sum(mixed**2) == 4*np.sum((mixed/2)**2) > 0')

require((64*65//2-1,64//2+1,64+2+1,64+2+33) == (2079,33,67,99),
        '(64*65//2-1,64//2+1,64+2+1,64+2+33) == (2079,33,67,99)')


def cached_row():
    queries = np.eye(3)[[1, 0, 0]]
    keys = np.diag([1., 0., 0.])
    values = np.array([1., 0., 0.])

    def layer(n, gram):
        scores = queries[:n] @ gram @ keys[:n].T / math.sqrt(3)
        weights = np.tril(np.exp(scores))
        return (weights @ values[:n]) / weights.sum(axis=1)

    g2 = queries[:2].T @ queries[:2]
    g3 = queries.T @ queries
    old = layer(2, g2)
    fresh = layer(3, g3)
    frozen = layer(3, g2)
    require(np.allclose(old, frozen[:2], atol=1e-14, rtol=0), "frozen Gram")
    stale = fresh.copy()
    stale[1] = old[1]
    delta = fresh.mean() - stale.mean()
    result = (old[1], fresh[1], delta)
    require([round(x, 6) for x in result] == [0.640457, 0.760368, 0.039970],
            "fresh and stale attention")


cached_row()
print("Log odds, mixed derivative normalization, prefix Gram and panel sizes checked")


def single_head():
    # The last symbol selects the endpoint. Every prefix starts with the same base.
    q, probes = 63, 2
    base = [q]*(probes+1) + list(range(q))
    order = list(range(33))
    untied = [base + [j] for j in order]
    tied = [base + order[:j+1] for j in order]
    require([len(w) for w in untied] == [67]*33 and
            [len(w) for w in tied] == list(range(67, 100)), "prefix lengths")
    for panel in (tied, untied):
        require([w[-1] for w in panel] == order and all(len(w)-1 >= 64+probes for w in panel),
                "ordered endpoints and nullspace dimension")
    nodes = {(sign*k) % 131 for sign in (-1, 1) for k in range(1, 33)}
    require(len(nodes) == 64, "conjugate node collision")
    require(all((2*k*gap) % 262 != 131 for k in nodes for gap in range(1, 65)),
            "rotation by an odd multiple of pi")
    require(32*63 < 2079 == 33*63, "single head capacity")
    print("Checked 33 endpoints, 67 to 99 positions and 64 distinct rotary nodes")


single_head()
