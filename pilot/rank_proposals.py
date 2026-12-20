"""Generate integer candidates with SciPy, or check supplied integers without an SVD."""
import argparse
import gzip
import json
from pathlib import Path

import numpy as np

from audit_panel import ROOT, RECORD, SHAPE, audit, decode, read, require
from panel_ranks import digest, full_count, rounded, trace_cap

TARGETS = {"m1-h12": (115, 1999), "m1-h10": (138, 1995)}


def propose(calls, a, original, q):
    from scipy.linalg import norm, svd
    axis = a.astype(float) / norm(a.astype(float))
    normalized = calls / norm(calls @ axis, axis=1)[:, None, None]
    weights = np.ones(64)
    for step in range(9):
        matrix = (normalized * np.sqrt(weights)[:, None, None]).reshape(4096, -1)
        vectors = svd(matrix, full_matrices=False)[2][::-1]
        if step == 0:
            for test in original["trace"]:
                n = test["q"]
                yield f"Z{n}", rounded(vectors[:n], 49)
        bottom = vectors[:q]
        costs = ((normalized @ bottom.T)**2).sum(axis=(1, 2))
        weights *= np.sqrt(costs / costs.mean())
        weights /= weights.mean()
    yield f"weighted-Z{q}", rounded(bottom, 49)
    if "equal_weights" in original:
        u, s, vt = svd(calls.reshape(4096, -1), full_matrices=False)
        yield "L", rounded(u*s, 72)
        yield "V", rounded(vt, 56)


def verify(blocks, folder, generate):
    witness = decode(gzip.decompress(RECORD.read_bytes()))
    audit(witness)
    records = {f'm{r["model"]}-h{r["head"]:02d}': r for r in witness["heads"]}
    original = read(ROOT / "panel_ranks.json")
    if generate:
        folder.mkdir(parents=True, exist_ok=False)
    result = {}
    for stem, (q, cap) in TARGETS.items():
        ref, rec = original[stem], records[stem]
        calls = np.load(blocks / (stem + ".npy"), allow_pickle=False)
        require(calls.shape == SHAPE and calls.dtype == np.dtype("<f8") and
                digest(calls) == ref["stack"] == rec["stack"] and
                [digest(x) for x in calls] == [t["sha256"] for t in rec["calls"]],
                "Stack or call identity mismatch")
        a = np.array(rec["a"], dtype=np.int64)
        if generate:
            for label, matrix in propose(calls, a, ref, q):
                np.save(folder / f"{stem}-{label}.npy", matrix.astype("<i8"), allow_pickle=False)

        def load(label, shape):
            m = np.load(folder / f"{stem}-{label}.npy", allow_pickle=False)
            require(m.dtype == np.dtype("<i8") and m.shape == shape, "Invalid integer array")
            return m.astype(np.int64, copy=False)

        for test in ref["trace"]:
            n = test["q"]
            require(trace_cap(calls, a, load(f"Z{n}", (n, 2079))) == test, "Trace drift")
        item = trace_cap(calls, a, load(f"weighted-Z{q}", (q, 2079)))
        require(item["cap"] <= cap, "Insufficient trace bound")
        result[stem] = dict(stack=digest(calls), trace=[item])
        if "equal_weights" in ref:
            count = full_count(calls.reshape(4096, -1), load("L", (4096, 2079)),
                               load("V", (2079, 2079)))
            require(count == ref["equal_weights"], "Factor or residual drift")
    if not generate:
        require(result == read(ROOT / "panel_reweighted.json"), "Reweighted trace drift")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("blocks", type=Path)
    cli.add_argument("integers", type=Path)
    cli.add_argument("--generate", action="store_true", help="Write a new directory of proposals")
    args = cli.parse_args()
    print(json.dumps(verify(args.blocks, args.integers, args.generate), indent=2))
