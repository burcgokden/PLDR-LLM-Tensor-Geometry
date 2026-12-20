"""Audit the compressed inequalities, optionally evaluating every action from scratch."""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path
import re

import numpy as np

ROOT = Path(__file__).resolve().parent
RECORD = ROOT / "panel_witnesses.json.gz"
REFERENCE = "6e10432efef5e7373856d0c71bc3e8cd260bf729b2c151b2bf0233314aa55e94"
SHAPE = (64, 64, 2079)
SCALE = 2**49


def require(ok, problem):
    if not ok:
        raise ValueError(problem)


def decode(data):
    def unique(fields):
        require(len(fields) == len(dict(fields)), "Duplicate key")
        return dict(fields)
    return json.loads(data, object_pairs_hook=unique)


def read(path):
    return decode(path.read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def valid_sha(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def check_record(rec, key, shape=SHAPE, blocks=None):
    """Pure integer audit, with independent signed products if the payload is supplied."""
    count, height, width = shape
    require(all(type(rec[k]) is int for k in ("model", "head", "worst")) and
            (rec["model"], rec["head"]) == key and valid_sha(rec["stack"]) and
            len(rec["calls"]) == count, "Invalid head identity")
    vectors = [rec["a"], rec["c"]]
    for label, v in zip(("a_square", "c_square"), vectors, strict=True):
        require(len(v) == width and all(type(t) is int and abs(t) <= SCALE for t in v)
                and type(rec[label]) is int and rec[label] == sum(t*t for t in v) > 0,
                "Invalid proposal")
    if blocks is not None:
        from exact_panel import products, rounded
        require(blocks.shape == shape and blocks.dtype == np.dtype("<f8") and
                np.isfinite(blocks).all() and digest(blocks.tobytes()) == rec["stack"],
                "Invalid stack payload")
        exps = [math.frexp(float(abs(call).max()))[1] for call in blocks]
        require(all(-900 < e < 900 for e in exps), "Exponent out of range")
        scaled = rounded(blocks, (49-np.asarray(exps))[:, None, None])
        actions = products(scaled.reshape(-1, width), np.asarray(vectors, dtype=np.int64))
        lengths = (actions.reshape(count, height, 2)**2).sum(axis=1)
        # ceil(sqrt(height)/2) times the vector 1-norm bounds the rounding error.
        penalty = (math.isqrt(height-1)//2 + 1)
        errors = [penalty*sum(map(abs, v)) for v in vectors]
    ratios = []
    for i, row in enumerate(rec["calls"]):
        require(all(type(row[k]) is int for k in ("call", "D", "U", "exponent", "numerator",
                                                  "denominator")) and row["call"] == i+1
                and valid_sha(row["sha256"]) and -900 < row["exponent"] < 900
                and min(row["D"], row["U"]) > 0, "Invalid call")
        if blocks is not None:
            require(digest(blocks[i].tobytes()) == row["sha256"] and row["exponent"] == exps[i],
                    "Call identity or scale mismatch")
            require(row["D"] == math.isqrt(lengths[i, 0])-errors[0] and
                    row["U"] == math.isqrt(lengths[i, 1])+errors[1]+1, "Wrong action bounds")
        num = row["U"]**2 * rec["a_square"]
        den = row["D"]**2 * rec["c_square"]
        require((num, den) == (row["numerator"], row["denominator"]), "Wrong cross-products")
        for k in (8, 9):
            require(row[f"below_1e{k}"] is (num * 10**(2*k) < den), "Wrong strict cutoff")
        ratios.append(Fraction(num, den))
    require(rec["worst"] == 1+ratios.index(max(ratios)), "Wrong maximizing call")
    return max(ratios)


def inventory(info):
    sources = read(ROOT / "sources.json")
    require(info["inputs"] == sources and len({r["path"] for r in sources}) == len(sources) == 17
            and info["shape"] == list(SHAPE) and info["layout"] == "C <f8"
            and info["precision"] == "float64" and info["batch"] in (1, 2)
            and set(info["models"]) == set("12345"), "Invalid source inventory")
    for m in range(1, 6):
        model = info["models"][str(m)]
        files = (f"transfer{m}.npz", f"prefix{m}.npz", "directions.py", "response.py")
        require(model["fit"] == {s: digest((ROOT / s).read_bytes()) for s in files}, "Fit drift")
        with np.load(ROOT / files[1], allow_pickle=False) as f:
            for field in ("test", "validation"):
                ref = f[field][:64] if field == "test" else f[field]
                require(model[field] == ref.tolist() and len(set(map(tuple, ref))) == len(ref),
                        "Reordered or duplicate keys")


def keys():
    return [(m, h) for m in range(1, 6) for h in range(1, 15)]


def pack(records, blocks):
    witness = dict(run=read(records / "run.json"), scale=SCALE, heads=[])
    for m, h in keys():
        stem = f"m{m}-h{h:02d}"
        item = read(records / (stem + ".json"))
        stack = np.load(blocks / (stem + ".npy"), mmap_mode="r", allow_pickle=False)
        ratios = [Fraction(r["numerator"], r["denominator"]) for r in item["calls"]]
        witness["heads"].append(dict(item, stack=digest(stack.tobytes()),
                                     worst=1+ratios.index(max(ratios))))
    return witness


def audit(witness, blocks=None):
    inventory(witness["run"])
    require(witness["scale"] == SCALE and len(witness["heads"]) == 70, "Invalid panel")
    maxima, calls = {}, {}
    for key, item in zip(keys(), witness["heads"], strict=True):
        m, h = key
        stack = None if blocks is None else np.load(
            blocks / f"m{m}-h{h:02d}.npy", mmap_mode="r", allow_pickle=False)
        maxima[key] = check_record(item, key, blocks=stack)
        calls[key] = item["worst"]
    worst = max(maxima, key=maxima.get)
    return dict(calls=len(maxima)*64, recomputed=blocks is not None,
                worst=[*worst, calls[worst]], maximum_squared=str(maxima[worst]),
                undecided={str(k): [list(key) for key in maxima if maxima[key]*10**(2*k) >= 1]
                           for k in (8, 9)})


def levels(reference, *, actions=False, ranks=False, products=False):
    """Record completed checks independently. The products concern the five original trace cases."""
    return dict(panel_arithmetic=True, reference_bytes=reference, manifest=ranks,
                action_products=actions, factor_arithmetic=ranks, trace_arithmetic=ranks,
                factor_products=products, trace_products=products)


def report(raw, blocks=None, integers=None, *, require_reference=False):
    reference = digest(raw) == REFERENCE
    require(reference or not require_reference, "Expected the reference transcript")
    require(integers is None or (reference and blocks is not None),
            "Integer replay requires the reference and --blocks")
    result = decode(gzip.decompress(raw))
    summary = audit(result, blocks)
    if reference:
        from audit_ranks import audit_ranks
        audit_ranks(result)
        require(summary["undecided"] == {"8": [], "9": [[1, 12]]}
                and summary["worst"] == [1, 12, 6] and
                Fraction(summary["maximum_squared"]) < Fraction(2488, 10**12)**2, "Reference drift")
    if integers is not None:
        from rank_proposals import verify
        verify(blocks, integers, generate=False)
    return dict(summary, checks=levels(reference, actions=blocks is not None,
                                      ranks=reference, products=integers is not None))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--file", type=Path, default=RECORD)
    cli.add_argument("--blocks", type=Path, help="Verify each action from the .npy payloads")
    cli.add_argument("--pack", type=Path, help="Create a new --file from generated records and --blocks")
    cli.add_argument("--require-reference", action="store_true", help="Reject other compressed bytes")
    cli.add_argument("--integers", type=Path, help="With --blocks, replay the factors and five trace cases")
    opts = cli.parse_args()
    if opts.pack:
        if not opts.blocks or opts.file.resolve() == RECORD:
            cli.error("--pack requires --blocks and a new --file")
        result = pack(opts.pack, opts.blocks)
        data = json.dumps(result, separators=(",", ":"), sort_keys=True, allow_nan=False).encode()
        raw = gzip.compress(data, mtime=0)
    else:
        raw = opts.file.read_bytes()
    summary = report(raw, opts.blocks, opts.integers,
                     require_reference=opts.require_reference or opts.file.resolve() == RECORD)
    if opts.pack:
        with opts.file.open("xb") as out:
            out.write(raw)
    print(json.dumps(summary, indent=2))
