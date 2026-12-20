"""Generate or replay the 127-row trace certificate for model 1, head 12."""
import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path

import numpy as np

from audit_panel import RECORD, ROOT, SHAPE, decode, require
from panel_ranks import digest, rounded, trace_cap


def propose(calls, reference):
    """Candidate selection only. No floating-point decision is used for certification."""
    from scipy.linalg import norm, svd
    x = np.asarray(reference, dtype=np.float64)
    k = calls / norm(calls @ (x / norm(x)), axis=1)[:, None, None]
    weights = np.ones(64)
    for _ in range(22):
        matrix = (np.sqrt(weights)[:, None, None] * k).reshape(4096, 2079)
        _, s, right = svd(matrix, full_matrices=False)
        q = np.count_nonzero(s < s[0]*1e-8)
        z, rows = right[0], right[::-1][:q].copy()
        costs = np.sum((k @ rows.T)**2, axis=(1, 2)) / np.sum((k @ z)**2, axis=1)
        weights *= np.sqrt(costs / costs.mean())
        weights /= weights.mean()
    return rounded(z, 49), rounded(rows, 49)


def stack(blocks, record):
    calls = np.load(blocks / "m1-h12.npy", allow_pickle=False)
    require(calls.shape == SHAPE and calls.dtype == np.dtype("<f8")
            and np.isfinite(calls).all() and digest(calls) == record["stack"]
            and [digest(m) for m in calls] == [r["sha256"] for r in record["calls"]],
            "Stack or call identity mismatch")
    return calls


FOLDER = ROOT / "trace127"
PIN = "85066078861b1c919686131009144139f80bda4cb8d2f92335ee2fc7b46a2fe6"


def reference():
    from audit_panel import REFERENCE, digest as sha
    raw = RECORD.read_bytes()
    require(sha(raw) == REFERENCE, "Changed panel transcript")
    item = decode(gzip.decompress(raw))["heads"][11]
    require((item["model"], item["head"]) == (1, 12)
            and [r["call"] for r in item["calls"]] == list(range(1, 65)), "Wrong call order")
    return item


def arrays(folder):
    def load(name, shape):
        m = np.load(folder / name, allow_pickle=False)
        require(m.dtype == np.dtype("<i8") and m.shape == shape and
                m.min() >= -(1 << 49) and m.max() <= 1 << 49, "Invalid integer proposal")
        return m.astype(np.int64, copy=False)
    return load("axis.npy", (2079,)), load("rows.npy", (127, 2079))


def metadata(folder, rec, axis, rows, bound):
    from audit_panel import digest as sha
    return dict(model=1, head=12, stack=rec["stack"], scale=49, cutoff="1/100000000",
                layout="C <i8", axis=digest(axis), trace=bound,
                files={p: sha((folder / p).read_bytes()) for p in ("axis.npy", "rows.npy")},
                calls=[dict(call=t["call"], sha256=t["sha256"], shift=52-t["exponent"])
                       for t in rec["calls"]])


def verify(folder=FOLDER, blocks=None, *, fixed=True):
    from audit_panel import digest as sha
    from audit_ranks import trace
    rec = reference()
    data = (folder / "bound.json").read_bytes()
    if fixed:
        require(sha(data) == PIN, "Changed trace record")
    else:
        require(blocks is not None, "New proposals require matrix replay")
    axis, rows = arrays(folder)
    info = decode(data)
    bound = info["trace"]
    trace(bound, 127, 1997)
    require(bound["rows"] == digest(rows) and info == metadata(folder, rec, axis, rows, bound),
            "Changed trace proposal or inputs")
    require(Fraction(bound["T"]) < Fraction(1132, 25), "Trace cost exceeds target")
    if blocks is not None:
        actual = trace_cap(stack(blocks, rec), axis, rows)
        require(actual == bound, "Recomputed trace differs")
    return dict(fixed=fixed, trace_arithmetic=True, trace_products=blocks is not None,
                axis=info["axis"], stack=info["stack"], trace=bound)


def generate(blocks, folder):
    rec = reference()
    calls = stack(blocks, rec)
    axis, rows = propose(calls, rec["a"])
    bound = trace_cap(calls, axis, rows)
    folder.mkdir(parents=True, exist_ok=False)
    for name, x in [("axis", axis), ("rows", rows)]:
        np.save(folder / name, x.astype("<i8"), allow_pickle=False)
    info = metadata(folder, rec, axis, rows, bound)
    (folder / "bound.json").write_text(json.dumps(info, indent=2) + "\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--blocks", type=Path, help="Replay from m1-h12.npy with signed integer products")
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--generate", type=Path, help="Run the search into a new directory and verify it")
    group.add_argument("--proposal", type=Path, help="Check new proposals against the same target")
    args = cli.parse_args()
    folder = args.generate or args.proposal
    if folder and not args.blocks:
        cli.error("a new proposal requires --blocks")
    if args.generate:
        generate(args.blocks, args.generate)
    print(json.dumps(verify(folder or FOLDER, args.blocks, fixed=folder is None), indent=2))
