"""Export model 3, head 1 row arrays and validation fits for Appendix D.5."""
import argparse
from hashlib import sha256
from pathlib import Path

import numpy as np


def archive(folder, F, w59, w64):
    assert F.shape == (4096, 64, 64)
    assert np.isfinite(F).all() and np.array_equal(F, F.transpose(0, 2, 1))
    folder.mkdir(exist_ok=True)
    print("Unpacked F", sha256(F.astype("<f8").tobytes()).hexdigest())
    i, j = np.triu_indices(64)
    for k, block in enumerate(np.split(F, 2)):
        np.savez_compressed(folder / f"rows{k}.npz", upper=block[:, i, j])
    np.savez_compressed(folder / "fits.npz", w59=w59, w64=w64)


def extract(folder, device):
    import torch
    from article_panels import inputs, refit
    from directions import unpack, directions
    from response import Decoder

    torch.set_num_threads(1)
    torch.set_default_dtype(torch.float64)
    with torch.no_grad():
        net = Decoder(3, device)
        net.basis()

        def blocks(name):
            ids = inputs(name, device)[0]
            return torch.cat([net.differential(net.last_inputs(batch), False)[0][:, 0]
                              for batch in ids.split(2)])

        F = unpack(blocks("test").flatten(0, 1).cpu().numpy())
        w64 = directions(3)[0][1, 0]
        fit = refit(net, blocks("validation")[None, :59])
        w59 = unpack(fit.squeeze(-1).cpu().numpy())[0]
        archive(folder, F, w59, w64)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--device", default="cuda:0")
    args = parser.parse_args()
    extract(args.folder, args.device)
