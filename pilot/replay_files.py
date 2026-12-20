"""Identify the optional external NumPy arrays separately from the distributed archive."""
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

from audit_panel import ROOT, read, require
from panel_ranks import digest
from trace_example import reference


def describe(path, scale):
    with path.open("rb") as stream:
        file_hash = hashlib.file_digest(stream, "sha256").hexdigest()
    value = np.load(path, allow_pickle=False, mmap_mode="r")
    require(value.flags.c_contiguous, "Expected C-contiguous arrays")
    return dict(bytes=path.stat().st_size, shape=list(value.shape), dtype=value.dtype.str,
                binary_scale=scale, file_sha256=file_hash, payload_sha256=digest(value))


def inventory(blocks, integers):
    import gzip
    from audit_panel import RECORD, decode
    reference()
    data = decode(gzip.decompress(RECORD.read_bytes()))
    run = data["run"]
    info = {k: run[k] for k in ("python", "numpy", "scipy", "torch", "cuda", "hardware",
                                "precision", "batch", "jobs")}
    files = {}
    for rec in data["heads"]:
        name = f'm{rec["model"]}-h{rec["head"]:02d}.npy'
        row = describe(blocks / name, 0)
        require(row["payload_sha256"] == rec["stack"] and row["dtype"] == "<f8"
                and row["shape"] == run["shape"], "Wrong block " + name)
        files["blocks/" + name] = row
    original = read(ROOT / "panel_ranks.json")
    for stem, records in original.items():
        for letter, scale in (("L", 72), ("V", 56)) if "equal_weights" in records else ():
            name = f"{stem}-{letter}.npy"
            row = describe(integers / name, scale)
            require(row["payload_sha256"] == records["equal_weights"][letter], "Wrong factor")
            files["integers/" + name] = row
        for prefix, tests in [("", records), ("weighted-", read(ROOT / "panel_reweighted.json")[stem])]:
            for test in tests["trace"]:
                name = f'{stem}-{prefix}Z{test["q"]}.npy'
                row = describe(integers / name, 49)
                require(row["payload_sha256"] == test["rows"], "Wrong trace rows")
                files["integers/" + name] = row
    return dict(order="C", block_environment=info, files=files)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("blocks", type=Path)
    cli.add_argument("integers", type=Path)
    args = cli.parse_args()
    actual = inventory(args.blocks, args.integers)
    require(actual == read(ROOT / "replay_files.json"), "Different replay files")
    print(json.dumps(dict(files=len(actual["files"]), bytes=sum(t["bytes"] for t in actual["files"].values()))))
