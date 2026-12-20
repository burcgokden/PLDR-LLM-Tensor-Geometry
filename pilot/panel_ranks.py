"""Certify equal-weight full count and selected uniform upper bounds on two stacks."""
import argparse
from fractions import Fraction
import hashlib
import json
from math import isqrt, floor
from pathlib import Path

import numpy as np

from exact_panel import products, rounded


def digest(x):
    return hashlib.sha256(x.astype(x.dtype.newbyteorder("<"), copy=False).tobytes()).hexdigest()


def factor_bounds(rows):
    """Bound singular values using the row norms and normalized Gram radii."""
    gram = abs(products(rows, rows))
    lengths = np.frompyfunc(isqrt, 1, 1)(gram.diagonal())
    if min(lengths) <= 0:
        raise ValueError("Zero row")
    np.fill_diagonal(gram, 0)
    grid = 10**15
    radius = 0
    for i, row in enumerate(gram):
        denom = lengths[i] * lengths
        radius = max(radius, sum((grid*row + denom - 1)//denom))
    delta = Fraction(radius, grid)
    if delta >= 1:
        raise ValueError("Inconclusive Gram estimate")
    lo, hi = min(lengths), max(lengths)+1
    return lo*(1-delta), hi*(1+delta), dict(lo=lo, hi=hi, radius=str(delta))


def full_count(stack, left, right):
    """Check any proposed integer factors, independent of how they were found."""
    if (stack.shape != (4096, 2079) or left.shape != stack.shape or
            right.shape != (2079, 2079) or stack.dtype != np.dtype("<f8")):
        raise ValueError("Wrong stack or factor shape")
    target = rounded(stack, 72)
    a, b, l_info = factor_bounds(left.T)
    c, d, r_info = factor_bounds(right)
    scale = 1 << 56
    mass = 0
    for start in range(0, len(stack), 128):
        sl = slice(start, start + 128)
        error = products(left[sl], right.T) - target[sl].astype(object)*scale
        ceilings = (abs(error) + scale - 1)//scale
        mass += sum(int(t)**2 for t in ceilings.flat)
    rho = isqrt(mass)+1 + isqrt(target.size // 4)+1
    lower, upper = (a*c/scale - rho)/2**72, (b*d/scale + rho)/2**72
    if lower*10**9 <= upper:
        raise ValueError("Full count not certified at 1e-9")
    return dict(stack=digest(stack), M=digest(target), L=digest(left), V=digest(right),
                left=l_info, right=r_info, mass=mass, rho=rho, lower=str(lower),
                upper=str(upper), ratio_lower=str(lower/upper), full_at_1e9=True)


def trace_cap(calls, a, rows):
    q = len(rows)
    if calls.shape != (64, 64, 2079) or rows.shape != (q, 2079) or a.shape != (2079,):
        raise ValueError("Wrong trace shapes")
    gram = products(rows, rows)
    eta = min(2*gram.diagonal() - abs(gram).sum(axis=1))
    if eta <= 0:
        raise ValueError("No positive Gram lower bound")
    exponents = np.frexp(np.max(abs(calls), axis=(1, 2)))[1]
    vectors = np.vstack((a, rows))
    margin = 4 * abs(vectors.astype(object)).sum(axis=1)
    action = products(rounded(calls, (52-exponents)[:, None, None]).reshape(4096, -1), vectors)
    lengths = np.frompyfunc(isqrt, 1, 1)((action.reshape(64, 64, -1)**2).sum(axis=1))
    lower = lengths[:, 0] - margin[0]
    if min(lower) <= 0:
        raise ValueError("Nonpositive reference action")
    upper = lengths[:, 1:] + margin[1:] + 1
    square = sum(int(t)**2 for t in a)
    costs = [Fraction(10**16*square*sum(row**2), eta*den**2)
             for row, den in zip(upper, lower, strict=True)]
    return dict(q=q, rows=digest(rows), eta=eta, call=1+costs.index(max(costs)),
                T=str(max(costs)), cap=2079-q+floor(max(costs)))


def verify(blocks, records):
    from scipy.linalg import svd, norm
    report = {}
    for head, tests in [(12, [(14, 2065), (96, 2013)]), (10, [(138, 2004)])]:
        stem = f"m1-h{head}"
        rec = json.loads((records / (stem + ".json")).read_text())
        calls = np.load(blocks / (stem + ".npy"), allow_pickle=False)
        if (calls.shape != (64, 64, 2079) or calls.dtype != np.dtype("<f8") or
                not np.isfinite(calls).all() or rec["model"] != 1 or rec["head"] != head or
                [digest(m) for m in calls] != [r["sha256"] for r in rec["calls"]]):
            raise ValueError("Matrix identity mismatch")
        a = np.array(rec["a"], dtype=np.int64)
        axis = a.astype(float)/norm(a.astype(float))
        normalized = calls/norm(calls @ axis, axis=1)[:, None, None]
        _, _, vectors = svd(normalized.reshape(4096, -1), full_matrices=False)
        info = report[stem] = dict(stack=digest(calls), trace=[])
        for q, cap in tests:
            result = trace_cap(calls, a, rounded(vectors[-q:][::-1], 49))
            if result["cap"] > cap:
                raise ValueError(f"Insufficient trace bound for {stem}, q={q}")
            info["trace"].append(result)
        if head == 12:
            stack = calls.reshape(4096, -1)
            u, s, vt = svd(stack, full_matrices=False)
            info["equal_weights"] = full_count(stack, rounded(u*s, 72), rounded(vt, 56))
    return report


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("blocks", type=Path)
    args.add_argument("records", type=Path)
    opts = args.parse_args()
    print(json.dumps(verify(opts.blocks, opts.records), indent=2))
