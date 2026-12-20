"""Recompute the three-direction inputs for the 128-token test panel.

Use a separate working directory. No original measurement is overwritten.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import platform
import scipy
import panel_certificate as pc
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile

import numpy as np
from scipy.linalg import svdvals
import torch


def recompute(pilot, inputs, output, device, batch_size, records=None, retain=None, jobs=1):
    from directions import directions, validation_controls
    from call_energy import call_blocks, panel_keys

    if not __debug__:
        raise RuntimeError("The pilot requires assertion-enabled Python")
    archived = {name: checksum for checksum, name in
                (line.split() for line in (pilot / "SHA256SUMS").read_text().splitlines())}
    for m in range(1, 6):
        for name in (f"prefix{m}.npz", f"transfer{m}.npz"):
            pc.require(pc.digest(pilot / name) == archived[name], "Changed archived fit or keys")
    sources = json.loads((pilot / "sources.json").read_text())
    pc.require(len({item["path"] for item in sources}) == len(sources) == 17, "Expected 17 inputs")
    for item in sources:
        source = (inputs / item["path"]).resolve(strict=True)
        pc.require(not Path(item["path"]).is_absolute() and ".." not in Path(item["path"]).parts,
                   "Expected a relative source name")
        with source.open("rb") as handle:
            if hashlib.file_digest(handle, "sha256").hexdigest() != item["sha256"]:
                raise ValueError(item["path"])
        local = Path(item["path"])
        local.parent.mkdir(exist_ok=True)
        local.symlink_to(source)
    for source in pilot.glob("*.npz"):
        Path(source.name).symlink_to(source)
    for source in pilot.glob("*.npy"):
        Path(source.name).symlink_to(source)
    panel, indices = panel_keys("test")
    pc.require(len({tuple(k) for k in indices}) == 64, "Duplicate test keys")
    output.mkdir(parents=True, exist_ok=False)
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    if records:
        records.mkdir(parents=True, exist_ok=False)
        if retain:
            retain.mkdir(parents=True, exist_ok=False)
        info = dict(inputs=sources, shape=list(pc.SHAPE), layout="C <f8", batch=batch_size,
                    jobs=jobs, python=platform.python_version(), numpy=np.__version__,
                    scipy=scipy.__version__, torch=torch.__version__, cuda=torch.version.cuda,
                    device=device, hardware=torch.cuda.get_device_name(device) if device.startswith("cuda")
                    else platform.machine(), precision="float64", models={},
                    direction="validation transfer fit, plane projection, compressed unit coordinates")
    for m in range(1, 6):
        with np.load(pilot / f"prefix{m}.npz") as z:
            np.testing.assert_array_equal(indices, z["test"][:64])
        net, calls = call_blocks(m, device, panel, batch_size)
        stack = calls.reshape(14, -1, 2079)
        original, projected = directions(m)[0][:2]
        axes = (projected, *validation_controls(original))
        energies = {}
        for label, axis in zip(("projected", "rank_one", "shared"), axes, strict=True):
            q = net.compress(torch.as_tensor(axis.copy(), device=device))[:, 1:, None]
            energies[label] = (stack @ q).reshape(14, 64, 64).square().sum(-1).cpu().numpy()
        if records:
            with np.load(pilot / f"prefix{m}.npz") as z:
                info["models"][m] = dict(fit=pc.fit(pilot, m), test=indices.tolist(),
                                         validation=z["validation"].tolist())
            q = net.compress(torch.as_tensor(projected.copy(), device=device))[:, 1:]
            q = (q / torch.linalg.vector_norm(q, dim=1, keepdim=True)).cpu().numpy()
            def evaluate(h):
                stem = pc.filename(m, h+1)
                blocks = np.ascontiguousarray(calls[h].cpu().numpy(), dtype="<f8")
                rec, spectrum = pc.proposal(blocks, q[h])
                if retain:
                    np.save(retain / (stem + ".npy"), blocks, allow_pickle=False)
                (records / (stem + ".json")).write_text(
                    json.dumps(dict(model=m, head=h+1, **rec), separators=(",", ":")) + "\n")
                return spectrum
            with ThreadPoolExecutor(jobs) as pool:
                normalized = np.stack(list(pool.map(evaluate, range(14))))
            np.save(records / f"normalized{m}.npy", normalized, allow_pickle=False)
            (records / "run.json").write_text(json.dumps(info, indent=2) + "\n")
        singular = np.stack([svdvals(matrix.cpu().numpy()) for matrix in stack])
        np.savez_compressed(output / f"panel{m}.npz", test=indices, s=singular, **energies)
        print("Computed 14 spectra and 64 calls per head for model", m, flush=True)
        del net, calls, stack


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("inputs", "output"):
        parser.add_argument(field, type=Path)
    parser.add_argument("--device", default="cuda:0")
    parser.add_argument("--batch-size", type=int, choices=(1, 2), default=2)
    parser.add_argument("--certificates", type=Path, help="Record integer directions and per-call bounds")
    parser.add_argument("--retain", type=Path, help="Also save 4.77 GB of matrices for independent checks")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    if args.retain and not args.certificates:
        parser.error("--retain requires --certificates")
    records = args.certificates and args.certificates.resolve()
    retain = args.retain and args.retain.resolve()
    pilot, inputs, output = (p.resolve() for p in (Path(__file__).parent, args.inputs, args.output))
    sys.path.insert(0, str(pilot))
    with tempfile.TemporaryDirectory() as work:
        here = Path.cwd()
        try:
            os.chdir(work)
            recompute(pilot, inputs, output, args.device, args.batch_size, records, retain, args.jobs)
        finally:
            os.chdir(here)
