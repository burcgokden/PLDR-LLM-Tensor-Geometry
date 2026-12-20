"""Integer enclosures for the response of two common directions to whole calls."""
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

import numpy as np

LIMB = 1 << 25
SCALE = 1 << 49
SHAPE = (64, 64, 2079)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_blocks(blocks):
    require(blocks.shape == SHAPE and blocks.dtype == np.dtype("<f8") and
            np.isfinite(blocks).all(), "Expected 64 finite binary64 call matrices")


def products(matrix, vector):
    """Use signed high limbs and unsigned low limbs. Recombine as Python integers."""
    require(matrix.shape[-1:] == vector.shape and matrix.dtype == vector.dtype == np.int64,
            "Wrong dot product inputs")
    require(vector.size * LIMB**2 < 2**62 and
            all(-SCALE <= x.min() and x.max() <= SCALE for x in (matrix, vector)),
            "Unsafe limb bound")
    a, b = np.divmod(matrix, LIMB)
    c, d = np.divmod(vector, LIMB)
    return (((a @ c).astype(object)*LIMB + (a @ d).astype(object) +
             (b @ c).astype(object))*LIMB + (b @ d).astype(object))


def integer_direction(v):
    require(v.shape == (2079,) and np.isfinite(v).all() and np.max(np.abs(v)) <= 1,
            "Invalid proposed direction")
    return np.rint(v*SCALE).astype(np.int64).tolist()


def certificate(blocks, a, c):
    check_blocks(blocks)
    exps = np.frexp(np.max(np.abs(blocks), axis=(1, 2)))[1]
    require(np.all((-900 < exps) & (exps < 900)), "Unsupported block exponent")
    matrix = np.rint(np.ldexp(blocks, (49-exps)[:, None, None])).astype(np.int64)

    def bounds(v, sign):
        require(len(v) == SHAPE[-1] and all(type(x) is int and abs(x) <= SCALE for x in v),
                "Invalid integer direction")
        square = sum(x*x for x in v)
        require(square > 0, "Zero direction")
        # Rounding each entry by at most 1/2 costs at most 4 ||v||_1 in 64 rows.
        margin = sign * 4 * sum(map(abs, v)) + int(sign > 0)
        dots = products(matrix, np.asarray(v, dtype=np.int64))
        return square, [math.isqrt(sum(int(t)**2 for t in row)) + margin for row in dots]

    aa, lower = bounds(a, -1)
    cc, upper = bounds(c, 1)
    require(min(lower) > 0, "Nonpositive denominator bound")
    rows = []
    for i, (block, e, d, u) in enumerate(zip(blocks, exps, lower, upper, strict=True), 1):
        num, den = u*u*aa, d*d*cc
        rows.append(dict(call=i, sha256=hashlib.sha256(block.tobytes(order="C")).hexdigest(),
                         exponent=int(e), D=d, U=u, numerator=num, denominator=den,
                         below_1e8=num*10**16 < den, below_1e9=num*10**18 < den))
    return dict(a=a, c=c, a_square=aa, c_square=cc, calls=rows)


def proposal(blocks, x):
    from scipy.linalg import svd
    check_blocks(blocks)
    scale = np.linalg.norm(blocks @ x, axis=1)
    require(np.isfinite(scale).all() and min(scale) > 0, "Zero or invalid directional energy")
    normalized = (blocks / scale[:, None, None]).reshape(-1, SHAPE[-1])
    _, spectrum, right = svd(normalized, full_matrices=False, lapack_driver="gesdd")
    y = right[-1] / np.linalg.norm(right[-1])
    return certificate(blocks, integer_direction(x), integer_direction(y)), spectrum


def filename(model, head):
    return f"m{model}-h{head:02d}"


def fit(pilot, model):
    return {path.name: digest(path) for path in
            (pilot / f"transfer{model}.npz", pilot / f"prefix{model}.npz",
             pilot / "directions.py", pilot / "response.py")}


def verify_head(m, h, blocks, rec):
    fresh = dict(model=m, head=h, **certificate(blocks, rec["a"], rec["c"]))
    require(fresh == rec, f"Block digest, key or inequality mismatch in {filename(m,h)}")
    return max(Fraction(row["numerator"], row["denominator"]) for row in fresh["calls"])


def verify(pilot, records, retained):
    info = json.loads((records / "run.json").read_text())
    require(info["inputs"] == json.loads((pilot / "sources.json").read_text()) and
            len(info["inputs"]) == 17 and info["shape"] == list(SHAPE) and
            info["layout"] == "C <f8", "Changed input manifest or layout")
    excluded, maximum = {8: [], 9: []}, Fraction(0)
    for m in range(1, 6):
        with np.load(pilot / f"prefix{m}.npz") as data:
            require(info["models"][str(m)] == dict(fit=fit(pilot, m), test=data["test"][:64].tolist(),
                                                    validation=data["validation"].tolist()),
                    "Changed fit or ordered test keys")
        for h in range(1, 15):
            stem = filename(m, h)
            rec = json.loads((records / (stem + ".json")).read_text())
            blocks = np.load(retained / (stem + ".npy"), allow_pickle=False, mmap_mode="r")
            limit = verify_head(m, h, blocks, rec)
            maximum = max(limit, maximum)
            for k in excluded:
                if limit*10**(2*k) < 1:
                    excluded[k].append([m, h])
            print(stem, "64 exact checks passed", flush=True)
    return dict(excluded=excluded, maximum_squared=str(maximum),
                upper_in_trillionths=math.isqrt(int(maximum*10**24))+1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("pilot", "records", "retained"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    result = verify(args.pilot, args.records, args.retained)
    (args.records / "summary.json").write_text(json.dumps(result) + "\n")
    print({k: len(v) for k, v in result["excluded"].items()}, result["upper_in_trillionths"])
