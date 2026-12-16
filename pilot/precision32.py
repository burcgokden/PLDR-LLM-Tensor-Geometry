"""Joint validation-mean substitution with two matched binary32 paths."""
import argparse

import numpy as np
import torch

from call_energy import panel
from response import Decoder


@torch.no_grad()
def measure(model, panels, device):
    layer = "decoder.dec_layers.4.mha1."
    hi, lo = Decoder(model, device), Decoder(model, device)
    lo.w = {key: value.float() for key, value in lo.w.items()}
    # Rebuild rotary tables in binary32 for the path from embeddings.
    freq = 1 / (10000. ** (torch.arange(0, 64, 2).float()/64))
    angles = torch.outer(torch.arange(1024).float(), freq)
    lo.co = angles.cos()[None, :, None, :].to(device)
    lo.si = angles.sin()[None, :, None, :].to(device)
    stats = {}
    for mode, net in (("final", hi), ("full", lo)):
        def blocks(tokens):
            for tok in tokens.split(2):
                x, q, k, v = net.last_inputs(tok)[:4]
                yield net.metric(q, layer), x.float(), q.float(), k.float(), v.float()

        mean = torch.cat([r[0] for r in blocks(panels[0])]).double().mean(0).float()
        result = []
        for g, x, q, k, v in blocks(panels[1]):
            def logits(operator):
                weights = ((q[:, :, -1:] @ operator @ k.mT)/8).softmax(-1)
                h = (weights @ v).reshape(len(x), 896)
                return lo.affine(lo.post(h, x), "final_layer").double()

            native = g.float().contiguous()
            cache = mean.expand_as(native).contiguous()
            u, w = logits(native), logits(cache)
            if not torch.equal(u, logits(native)):
                raise ArithmeticError("Native replay differed")
            delta = w-u
            mse = (delta-delta.mean(1, keepdim=True)).square().mean(1)
            tv = (u.softmax(-1)-w.softmax(-1)).abs().sum(-1)/2
            changed = (native != cache).sum((1, 2, 3))
            result.append(torch.stack((mse, tv, changed)))
        stats[mode] = torch.cat(result, 1).cpu().numpy()
        if stats[mode].shape != (3, 64) or not np.isfinite(stats[mode]).all():
            raise ArithmeticError("Incomplete precision panel")
        err, tv, count = stats[mode]
        print(model, mode, "RMS", np.sqrt(err.mean()), "mean TV", tv.mean(),
              "zero calls", sum(err == 0), "differing entries", count.mean(), flush=True)
    np.savez_compressed(f"binary32_{model}.npz", **stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", default="cuda:0")
    parser.add_argument("--models", nargs="+", type=int, default=range(1, 6))
    args = parser.parse_args()
    torch.set_num_threads(1)
    torch.set_default_dtype(torch.float64)
    torch.set_float32_matmul_precision("highest")
    panels = [torch.as_tensor(panel(split)[0], device=args.device)
              for split in ("validation", "test")]
    for model in args.models:
        measure(model, panels, args.device)
