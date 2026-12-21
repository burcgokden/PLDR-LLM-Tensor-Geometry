"""Check Gram responses, query frames and decoder slot counts on finite examples."""
import math

import numpy as np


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
    q, padding, frame_size = 63, 2, 2
    base = [q] * (padding + 1) + list(range(q))
    order = list(range(33))
    untied = [base + [j] for j in order]
    tied = [base + order[:j+1] for j in order]
    require([len(w) for w in untied] == [67]*33 and
            [len(w) for w in tied] == list(range(67, 100)), "prefix lengths")
    for panel in (tied, untied):
        require([w[-1] for w in panel] == order and all(len(w) - 1 >= 64 + frame_size for w in panel),
                "ordered endpoints and nullspace dimension")
    nodes = {(sign*k) % 131 for sign in (-1, 1) for k in range(1, 33)}
    require(len(nodes) == 64, "conjugate node collision")
    require(all((2*k*gap) % 262 != 131 for k in nodes for gap in range(1, 65)),
            "rotation by an odd multiple of pi")
    require(32*63 < 2079 == 33*63, "single head capacity")
    print("Checked 33 endpoints, 67 to 99 positions and 64 distinct rotary nodes")


single_head()


def periodic_lookups():
    # Three distinct rotary nodes, but the slot map repeats after seven rows.
    step = 2 * np.pi / 7

    def rotated_bias(count):
        phases = step * np.arange(count)
        return np.column_stack((np.cos(phases), np.sin(phases), np.ones(count)))

    slots = rotated_bias(7)
    lookup = np.arange(14) % 7
    queries = slots[lookup]
    require(np.allclose(queries, rotated_bias(14)), "periodic rotation order")
    require(np.allclose(gram(slots), np.diag([3.5, 3.5, 7.])), "rotated query bias")
    require(len(queries) - np.linalg.matrix_rank(queries) == 11, "enumerated left nullity")

    # Five orthonormal columns pass the matrix test but request opposite
    # changes to the two copies of each of the first five slots.
    block = np.eye(7, 5)
    frame = np.vstack((block, -block)) / np.sqrt(2)
    require(np.allclose(gram(frame), np.eye(5)) and np.allclose(queries.T @ frame, 0),
            "five-column matrix frame")
    require(lookup[0] == lookup[7] and frame[0, 0] > 0 > frame[7, 0],
            "conflicting edits to one slot")

    # A slot edit has two equal copies. Scale by 1/sqrt(2) for multiplicity.
    rank = np.linalg.matrix_rank(slots)
    basis, _ = np.linalg.qr(slots, mode="complete")
    edits = basis[:, rank:] / np.sqrt(2)
    consistent = edits[lookup]
    require(edits.shape[1] == 4 and np.allclose(gram(consistent), np.eye(4))
            and np.allclose(queries.T @ consistent, 0), "slot-constrained frame")
    z = np.arange(12).reshape(4, 3) / 12
    perturbed = (slots + edits @ z)[lookup]
    require(np.allclose(gram(perturbed) - gram(queries), gram(z)), "slot Gram increment")
    print("Checked 14 lookups of 7 slots, 11 matrix directions and 4 slot directions")


def check_slots(layout, d, h, tied, b):
    # Compare the ordered prefix with the independently specified panel sum.
    q, n = (d - 1, h + 1) if layout == "anchor" else (d, h)
    tag = "probe" if layout == "distinct" else "repeat"
    # When b == q the smallest anchor ends at padding slot 0.
    offset = int(b == q)
    earlier = [("pad", k + offset) for k in range(n)]
    earlier.extend(("key", i) for i in range(q))
    if tied:
        earlier.extend((tag, i) for i in range(b))
    endpoint = ("pad", 0) if b == q else (tag, b)

    total = [("pad", k) for k in range(n + offset)]
    total.extend(("key", i) for i in range(q))
    if layout == "distinct":
        included = range(b + 1) if tied else [b]
        total.extend(("probe", i) for i in included)
    else:
        total.extend(("repeat", i) for i in range(q) if (i <= b if tied else i == b))

    case = (layout, d, h, tied, b)
    require(sorted(earlier + [endpoint]) == sorted(total), ("panel sum", case))
    require(len(earlier) == d + h + (b if tied else 0), ("row count", case))
    require(len(set(earlier)) == len(earlier) and endpoint not in earlier,
            ("distinct earlier slots", case))


def concrete_layouts():
    count = 0
    for d in range(3, 65):
        for h in (2, 3):
            for layout in ("distinct", "cyclic", "anchor"):
                calls = (d - 1) // 2 + 2 if layout == "anchor" else d // 2 + 1
                for tied in (False, True):
                    for b in range(calls):
                        check_slots(layout, d, h, tied, b)
                        count += 1
    require(count == 13144, "layout coverage")
    print(f"Checked {count} tagged slot enumerations at widths 3 through 64")


def first_metric_output():
    # A constant shift passes through the branch before row centering.
    def centered(x, scale):
        y = x + scale * x[0] * np.array([1., 0., 0.])
        return y - y.mean()

    x = np.array([1., -2., 3.])
    require(np.allclose(centered(x + 1, 0), centered(x, 0)), "zero first output")
    require(np.allclose(centered(x + 1, 1) - centered(x, 1), np.array([2., -1., -1.]) / 3),
            "shift at a different parameter")


periodic_lookups()
concrete_layouts()
first_metric_output()
