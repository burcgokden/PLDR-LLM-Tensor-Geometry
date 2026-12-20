"""Adversarial fixtures for the stored rank implications and their separate byte checks."""
import copy
import gzip
import json
import tempfile
import shutil

import numpy as np
import trace_example as example
from pathlib import Path
import unittest

from audit_ranks import ROOT, RECORD, audit_ranks, check, decode, manifest, read


class RankTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.w = decode(gzip.decompress(RECORD.read_bytes()))
        cls.original = read(ROOT / "panel_ranks.json")
        cls.weighted = read(ROOT / "panel_reweighted.json")

    def test_reference(self):
        result = audit_ranks(self.w)
        self.assertEqual(result["weighted"], {"m1-h12": [1999], "m1-h10": [1995]})
        self.assertEqual(result, check(dict(self.w, heads=self.w["heads"][::-1]),
                                       self.original, self.weighted))

    def test_factors(self):
        for key, value in [("stack", "a"*64), ("mass", 0), ("mass", -1), ("rho", 4791),
                           ("lower", "1"), ("upper", "0"), ("ratio_lower", "1/2"),
                           ("full_at_1e9", 1), ("full_at_1e9", False), ("V", "bad")]:
            data = copy.deepcopy(self.original)
            data["m1-h12"]["equal_weights"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                check(self.w, data, self.weighted)
        for key, value in [("lo", True), ("hi", 1), ("radius", "-1"), ("radius", "1"),
                           ("radius", "0/2"), ("radius", 0.0)]:
            data = copy.deepcopy(self.original)
            data["m1-h12"]["equal_weights"]["right"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                check(self.w, data, self.weighted)

    def test_traces(self):
        for key, value in [("cap", 1), ("q", 1), ("T", "-1/2"), ("call", 0), ("call", 65),
                           ("call", True), ("eta", 0), ("rows", "bad"), ("extra", 1)]:
            for pos in (0, 1):
                data = copy.deepcopy([self.original, self.weighted])
                data[pos]["m1-h10"]["trace"][0][key] = value
                with self.subTest(key=key, pos=pos), self.assertRaises(ValueError):
                    check(self.w, *data)

    def test_identity(self):
        with self.assertRaises(ValueError):
            decode(b'{"T":"1","T":"1"}')
        for key, value in [("trace", []), ("stack", "0"*64)]:
            data = copy.deepcopy(self.original)
            data["m1-h12"][key] = value
            with self.assertRaises(ValueError):
                check(self.w, data, self.weighted)
        with self.assertRaises(ValueError):
            check(self.w, self.original, {})

    def test_trace_example(self):
        result = example.verify()
        self.assertFalse(result["trace_products"])
        self.assertEqual((result["trace"]["cap"], result["trace"]["call"]), (1997, 51))
        with tempfile.TemporaryDirectory() as scratch:
            for case in ("axis", "row", "cost", "order"):
                path = Path(scratch) / case
                shutil.copytree(example.FOLDER, path)
                if case == "axis":
                    np.save(path / "axis.npy", np.asarray(self.w["heads"][11]["a"], dtype="<i8"))
                elif case == "row":
                    rows = np.load(path / "rows.npy", allow_pickle=False)
                    rows[1, 0] += 1
                    np.save(path / "rows.npy", rows)
                else:
                    info = read(path / "bound.json")
                    if case == "cost":
                        info["trace"]["T"] = "45"
                    else:
                        info["calls"].reverse()
                    (path / "bound.json").write_text(json.dumps(info))
                with self.subTest(case=case), self.assertRaises(ValueError):
                    example.verify(path)
        axis, rows = example.arrays(example.FOLDER)
        rows[1] = rows[0]
        with self.assertRaisesRegex(ValueError, "No positive Gram"):
            example.trace_cap(np.broadcast_to(0., example.SHAPE), axis, rows)

    def test_digest_is_separate(self):
        data = copy.deepcopy(self.original)
        data["m1-h12"]["equal_weights"]["mass"] += 1  # Same integer square root.
        check(self.w, data, self.weighted)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sums = (ROOT / "SHA256SUMS").read_bytes()
            (root / "SHA256SUMS").write_bytes(sums)
            for line in sums.decode().splitlines():
                name = line.split("  ")[1]
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                if name == "panel_ranks.json":
                    path.write_text(json.dumps(data))
                else:
                    path.symlink_to(ROOT / name)
            with self.assertRaisesRegex(ValueError, "changed input panel_ranks"):
                manifest(root)
            (root / "SHA256SUMS").write_bytes(sums.splitlines(keepends=True)[0])
            with self.assertRaisesRegex(ValueError, "inventory"):
                manifest(root)
