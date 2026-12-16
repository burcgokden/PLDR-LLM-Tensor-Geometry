"""Check the console statistics against the offline CSV tables, without PyTorch."""
import csv
import numpy as np
from diagnostics import transfer_summary


def main():
    with open("heads_summary.csv", newline="") as src:
        heads = list(csv.DictReader(src))
    with open("interventions.csv", newline="") as src:
        joints = {int(r["model"]): r for r in csv.DictReader(src) if r["head"] == "all"}
    for m in range(1, 6):
        with np.load(f"transfer{m}.npz") as t, np.load(f"replay{m}.npz") as r:
            stats = transfer_summary(t["c"], t["d"], r["matched"][0], t["change"])
        ordered = sorted(float(x["test_fraction"]) for x in heads if int(x["model"]) == m)
        assert len(ordered) == 14
        assert stats["median leading-direction test fraction"] == (ordered[6]+ordered[7])/2
        for tag in ("matched", "mixed"):
            np.testing.assert_allclose(stats[tag+" joint centered-logit RMS"],
                                       float(joints[m][tag+"_rms"]), rtol=1.e-14, atol=0)
        print(m, stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
