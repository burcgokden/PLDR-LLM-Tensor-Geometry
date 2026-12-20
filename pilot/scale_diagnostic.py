"""Exact retrospective maximin scale on stored binary64 responses, with tangent certificates."""
from fractions import Fraction as Q
from itertools import combinations
import json
from statistics import median

import numpy as np

from audit_panel import ROOT, require


def curves(length):
    for m in range(1, 6):
        with np.load(ROOT / f"cross{m}_{length}.npz", allow_pickle=False) as data:
            i, = np.flatnonzero(data["lengths"] == 128)
            for h in range(14):
                e, c, p = (sum(Q.from_float(float(x)) for x in row) for row in
                           (data["E"][h], data["C"][i, 0, h], data["P"][i, 0, h]))
                require(min(e, c, p) > 0, "Nonpositive energy or alignment")
                yield f"{m}.{h+1}", (2*c/e, p/e)


def solve(length):
    coefficients = dict(curves(length))
    require(len(coefficients) == 70, "Head count")
    pairs = list(coefficients.values())
    end = min(a/b for a, b in pairs)
    trials = {a/(2*b) for a, b in pairs}
    trials.update((a-c)/(b-d) for (a, b), (c, d) in combinations(pairs, 2) if b != d)

    def gains(s):
        return [s*(a-b*s) for a, b in pairs]

    scale = max((s for s in trials if 0 < s < end), key=lambda s: min(gains(s)))
    values = gains(scale)
    worst = min(values)
    active = [name for name, v in zip(coefficients, values, strict=True) if v == worst]
    slopes = [a-2*b*scale for a, b in (coefficients[k] for k in active)]
    require(min(slopes) <= 0 <= max(slopes), "Missing slope certificate")
    return dict(tokens=length, positive_until=str(end), scale=str(scale), worst=str(worst),
                median=str(median(values)), active=active, slopes=list(map(str, slopes)),
                negative_at_one=sum(v < 0 for v in gains(1)))


if __name__ == "__main__":
    print(json.dumps([solve(length) for length in (67, 128, 256, 512, 1024)], indent=2))
