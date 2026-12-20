"""Measure how replacing the last input changes earlier final-layer rotated queries."""
import argparse
import hashlib
import json
from contextlib import chdir
from pathlib import Path
import tempfile

import numpy as np
import torch

from audit_panel import ROOT, read, require
from call_energy import Decoder, panel_keys


def measure(model, device, tokens, keys):
    with np.load(ROOT / f"prefix{model}.npz", allow_pickle=False) as f:
        np.testing.assert_array_equal(keys, f["test"][:64])
    net = Decoder(model, device)
    absolute, relative, ratios = [], [], []
    duplicate = 0.0
    for i, original in enumerate(tokens):
        changed = original.copy()
        offset = next(j for j in range(1, len(tokens)) if tokens[(i+j) % len(tokens), -1] != original[-1])
        changed[-1] = tokens[(i+offset) % len(tokens), -1]
        batch = np.stack([original, original, changed])
        q = net.last_inputs(torch.as_tensor(batch, device=device))[1]
        require(q.shape == (3, 14, 128, 64) and q.dtype == torch.float64 and
                torch.isfinite(q).all().item(), "Unexpected rotated queries")
        duplicate = max(duplicate, (q[0]-q[1]).abs().max().item())
        baseline = q[0, :, :-1]
        delta = q[2, :, :-1]-baseline
        lengths = torch.linalg.vector_norm(baseline, dim=(0, 2))
        require(lengths.min().item() > 0, "Zero reference row")
        changes = torch.linalg.vector_norm(delta, dim=(0, 2))
        absolute.append(changes.cpu().numpy())
        relative.append((changes/lengths).cpu().numpy())
        ratios.append((torch.linalg.vector_norm(delta)/torch.linalg.vector_norm(baseline)).item())
    stats = {}
    for name, rows in (("absolute", absolute), ("relative", relative)):
        stats[name] = dict(median_by_row=np.median(rows, axis=0).tolist(),
                           max_by_row=np.max(rows, axis=0).tolist(), median=float(np.median(rows)))
    return dict(model=model, calls=len(tokens), max_duplicate_entry=duplicate,
                median_prefix_ratio=float(np.median(ratios)), **stats)


@torch.inference_mode()
def run(inputs, device):
    sources = read(ROOT / "sources.json")
    require(len({r["path"] for r in sources}) == len(sources) == 17, "Wrong inputs")
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    with tempfile.TemporaryDirectory() as scratch, chdir(scratch):
        for row in sources:
            path = Path(row["path"])
            require(not path.is_absolute() and ".." not in path.parts, "Invalid source path")
            with (inputs / path).open("rb") as file:
                require(hashlib.file_digest(file, "sha256").hexdigest() == row["sha256"], str(path))
            path.parent.mkdir(exist_ok=True)
            path.symlink_to(inputs / path)
        tokens, keys = panel_keys("test")
        require(tokens.shape == (64, 128) and len(set(tokens[:, -1])) > 1, "Invalid panel")
        return dict(torch=str(torch.__version__), device=device, precision="float64", batch=3,
                    rows=list(range(1, 128)), panels=[measure(m, device, tokens, keys)
                                                    for m in range(1, 6)])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("inputs", type=Path)
    cli.add_argument("--device", default="cuda:0")
    opts = cli.parse_args()
    print(json.dumps(run(opts.inputs.resolve(), opts.device), indent=2, allow_nan=False))
