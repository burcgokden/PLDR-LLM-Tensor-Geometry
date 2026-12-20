"""Small CPU checks. No checkpoints or optional scientific packages are needed."""
import copy
from fractions import Fraction
import math
import gzip
import json
import unittest

import numpy as np

from audit_panel import SCALE, RECORD, report, check_record, decode, digest
from exact_panel import products


class TestPanel(unittest.TestCase):
    def setUp(self):
        self.j = np.array([np.diag([1., 2.**-10])]*2, dtype="<f8")
        # The block exponent is 1. Here the rescaled entries are already integers.
        a, c = [SCALE, 0], [0, SCALE]
        d, u = SCALE*(2**48-1), SCALE*(2**38+1)+1
        rows = [dict(call=i+1, sha256=digest(block.tobytes()), exponent=1, D=d, U=u,
                     numerator=(u*SCALE)**2, denominator=(d*SCALE)**2,
                     below_1e8=False, below_1e9=False) for i, block in enumerate(self.j)]
        self.rec = dict(model=1, head=1, stack=digest(self.j.tobytes()), a=a, c=c,
                        a_square=SCALE**2, c_square=SCALE**2, worst=1, calls=rows)

    def verify(self, rec=None, blocks=None):
        return check_record(self.rec if rec is None else rec, (1, 1), self.j.shape,
                            self.j if blocks is None else blocks)

    def test_exact_boundary(self):
        tau = Fraction(1, 1024)
        for weights in [(0, 0), (0, 3), (2, 0), (2, 3)]:
            spectrum = [sum(w*Fraction(float(m[i, i]))**2 for m, w in zip(self.j, weights))
                        for i in range(2)]
            def count(t):
                return sum(v > t*t*max(spectrum) for v in spectrum)
            self.assertEqual(count(tau), int(any(weights)))
            self.assertEqual(count(tau-Fraction(1, 2**30)), 2*int(any(weights)))
        self.assertGreater(self.verify(), tau**2)  # The enclosure spends a rounding margin.

    def test_changed_records(self):
        for field, bad in [("D", 0), ("U", 12), ("call", 2), ("exponent", 0),
                           ("sha256", "0"*64), ("below_1e8", True), ("below_1e9", True),
                           ("numerator", 1), ("denominator", True)]:
            r = copy.deepcopy(self.rec)
            r["calls"][0][field] = bad
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.verify(r)
        for key, bad in [("a", [0, 0]), ("c", [0, SCALE-1]), ("a", [SCALE]), ("worst", 2),
                         ("stack", "0"*64), ("a", [0, SCALE]), ("head", 2)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.verify(dict(self.rec, **{key: bad}))
        with self.assertRaises(ValueError):
            decode('{"a":1,"a":1}')

    def test_alternate_transcript(self):
        raw = RECORD.read_bytes()
        ref = report(raw, require_reference=True)
        self.assertEqual({k for k, v in ref["checks"].items() if v},
                         {"reference_bytes", "manifest", "panel_arithmetic", "factor_arithmetic",
                          "trace_arithmetic"})
        data = decode(gzip.decompress(raw))
        for r in data["heads"][11]["calls"]:
            r["D"] *= 4
            r["denominator"] *= 16
            for k in [8, 9]:
                r[f"below_1e{k}"] = r["numerator"] * 10**(2*k) < r["denominator"]
        changed = gzip.compress(json.dumps(data).encode())
        altered = report(changed)
        self.assertEqual(altered["undecided"]["9"], [])
        self.assertFalse(altered["recomputed"])
        self.assertEqual([k for k, v in altered["checks"].items() if v], ["panel_arithmetic"])
        with self.assertRaisesRegex(ValueError, "reference transcript"):
            report(changed, require_reference=True)
        with self.assertRaisesRegex(ValueError, "Integer replay"):
            report(changed, integers="unused")
        # Even consistent ratios cannot substitute for the matrix actions.
        sample = copy.deepcopy(self.rec)
        for r in sample["calls"]:
            r["D"] *= 4
            r["denominator"] *= 16
        check_record(sample, (1, 1), self.j.shape)
        with self.assertRaisesRegex(ValueError, "Wrong action bounds"):
            self.verify(sample)

    def test_payload(self):
        for value in (math.inf, math.nan, .5):
            altered = self.j.copy()
            altered[0, 0, 0] = value
            with self.assertRaises(ValueError):
                self.verify(blocks=altered)
        with self.assertRaises(ValueError):
            self.verify(blocks=self.j[:1])
        changed = self.j.copy()
        changed[1, 0, 0] = .75
        rows = copy.deepcopy(self.rec["calls"])
        rows[1]["sha256"] = digest(changed[1].tobytes())
        ordered = dict(self.rec, stack=digest(changed.tobytes()), calls=rows)
        with self.assertRaises(ValueError):
            self.verify(ordered, changed)
        with self.assertRaises(ValueError):
            self.verify(ordered, changed[::-1])

    def test_wide_signed_arithmetic(self):
        b = 1 << 56
        x = np.array([[b, -b, 3, -9], [-b, b, 0, 7]], dtype=np.int64)
        np.testing.assert_array_equal(products(x, x), x.astype(object) @ x.astype(object).T)
        for bad in (np.array([[b+1]], dtype=np.int64), np.array([[-2**63]], dtype=np.int64),
                    np.ones((1, 4097), dtype=np.int64), x.astype(float)):
            with self.assertRaises(ValueError):
                products(bad, bad)


if __name__ == "__main__":
    unittest.main()
