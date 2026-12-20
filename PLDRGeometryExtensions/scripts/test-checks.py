"""Exercise limits, metadata and the axiom check on disposable files."""
import contextlib
import io
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

import yaml
import replay
import staged_comparator as staged
from metadata import ROOT, validate
from render import check_files, LIMIT

scanner = runpy.run_path(str(Path(__file__).resolve().parent / "check-lean-sources.py"))
check = scanner["check"]
axioms = runpy.run_path(str(Path(__file__).resolve().parent / "check-axioms.py"))


class Staging(unittest.TestCase):
    def test_failure_preserves_packages_and_exit(self):
        with tempfile.TemporaryDirectory() as tmp:
            project, dest, evidence = [Path(tmp)/p for p in ("project", "staged", "reports")]
            packages = project/".lake/packages"
            packages.mkdir(parents=True)
            (packages/"marker").write_text("ready")
            (dest/".lake").mkdir(parents=True)
            evidence.mkdir()
            command = ["bash", "-eo", "pipefail", "-c",
                       'test -f .lake/packages/marker; (echo signal; exit 23) | tee output']
            with self.assertRaises(SystemExit) as status:
                staged.compare(project, dest, evidence, command)
            self.assertEqual(status.exception.code, 23)
            self.assertEqual((evidence/"exit.status").read_text(), "23\n")
            self.assertEqual((evidence/"result.json").read_text().strip(), "signal")
            self.assertEqual((packages/"marker").read_text(), "ready")
            self.assertFalse((dest/".lake/packages").exists())

    def test_reject_unexpected_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest, evidence = Path(tmp), Path(tmp)/"log"
            evidence.mkdir()
            f = dest/"lakefile.toml"
            for name, path, local in [("PLGAShared", "../../Shared", True),
                                      ("Other", "../Shared", True), ("PLGAShared", "../Shared", False)]:
                f.write_text(f'[[require]]\nname = "{name}"\npath = "{path}"\n')
                with self.assertRaises(ValueError):
                    staged.relocate(dest, local, evidence)


class QualifiedNames(unittest.TestCase):
    def test_primed_reports(self):
        owners = {"Family'.first'": "Proofs.Panel", "Family.result''": "Solution"}
        out = ("OWNER Family'.first' Proofs.Panel\nOWNER Family.result'' Solution\n"
               "'Family'.first'' depends on axioms: [Quot.sound, propext]\n"
               "'Family.result''' does not depend on any axioms\n")
        self.assertEqual(replay.parse(out, owners),
                         {"Family'.first'": ["Quot.sound", "propext"], "Family.result''": []})
        for invalid in (out.replace("first'", "first", 1), out + out,
                        out.replace("Quot.sound", "sorryAx"), out.replace("Family.", "Family.."),
                        out.rsplit("\n", 2)[0], out.replace("propext", "Quot.sound")):
            with self.assertRaises(ValueError):
                replay.parse(invalid, owners)


class SharedStatus(unittest.TestCase):
    def test_reject_failed_replay_even_with_complete_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "replay.log"
            log.write_text("replaying RealCore.Example\n")
            log.with_suffix(".status").write_text("1\n")
            with self.assertRaisesRegex(ValueError, "Shared replay failed"):
                replay.shared_modules(log)
            log.with_suffix(".status").write_text("0\n")
            self.assertEqual(replay.shared_modules(log), ["RealCore.Example"])


class ExampleInventory(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name) / "IntegralRecovery"
        self.folder = self.project / "examples"
        self.folder.mkdir(parents=True)
        self.names = ("distortion.py", "integer.py", "zero_loss.py")
        for name in reversed(self.names):
            (self.folder / name).write_text(f"print('ran {name}')\n")

    def invoke(self, *errors):
        import sys
        script = Path(__file__).resolve().with_name("examples.py")
        for flags in ([], ["-O"], ["-OO"]):
            with self.subTest(flags=flags):
                run = subprocess.run([sys.executable, *flags, script], cwd=self.project,
                                     text=True, capture_output=True)
                if errors:
                    self.assertNotEqual(run.returncode, 0)
                    self.assertEqual(run.stdout, "")
                    for fragment in errors:
                        self.assertIn(fragment, run.stderr)
                else:
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout.splitlines(),
                                     [line for n in self.names for line in (f"examples/{n}", f"ran {n}")])

    def test_all_examples_once(self):
        self.invoke()

    def test_missing_one(self):
        (self.folder / "zero_loss.py").unlink()
        self.invoke("missing", "zero_loss.py")

    def test_unexpected(self):
        (self.folder / "extra.py").write_text("raise RuntimeError\n")
        self.invoke("unexpected", "extra.py")

    def test_renamed(self):
        (self.folder / "zero_loss.py").rename(self.folder / "loss.py")
        self.invoke("missing ['zero_loss.py']", "unexpected ['loss.py']")

    def test_empty(self):
        for name in self.names:
            (self.folder / name).unlink()
        self.invoke("missing", *self.names)

    def test_unknown_project(self):
        self.project = self.project.rename(self.project.with_name("Unknown"))
        self.invoke("Unknown project Unknown")


class Replay(unittest.TestCase):
    def setUp(self):
        self.owners = {"A.first": "Proofs.Attainment", "A.second": "SliceCore.Core"}
        self.local = {"Proofs.Attainment", "Solution"}
        self.shared = {"SliceCore.Core"}
        self.report = "".join(f"OWNER {n} {m}\n'{n}' depends on axioms: [propext]\n"
                              for n, m in self.owners.items())

    def test_omitted_local(self):
        with self.assertRaisesRegex(ValueError, "A.first"):
            replay.coverage("A", self.local, ["Solution"], self.owners)

    def test_omitted_shared(self):
        with self.assertRaisesRegex(ValueError, "A.second"):
            replay.coverage("Shared", self.shared, [], self.owners)

    def test_duplicate_or_extra(self):
        for line in ("Solution", "Other"):
            with self.assertRaises(ValueError):
                replay.coverage("A", self.local, [*self.local, line])
        with self.assertRaises(ValueError):
            replay.replayed("replaying Solution\nreplaying\n")

    def test_owner_and_project(self):
        local = replay.coverage("A", self.local, self.local)
        shared = replay.coverage("Shared", self.shared, self.shared)
        replay.join("A", local, shared, self.owners, self.report)
        with self.assertRaises(ValueError):
            replay.join("B", local, shared, self.owners, self.report)
        for report in (self.report.split("\n", 1)[1], self.report * 2):
            with self.assertRaises(ValueError):
                replay.join("A", local, shared, self.owners, report)


class Checks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.challenge = self.root / "Challenge.lean"
        self.header = b"module\npublic import Mathlib\n"

    def lint(self, data):
        self.challenge.write_bytes(data)
        with contextlib.redirect_stdout(io.StringIO()):
            return check(self.root)

    def test_manuscript_and_nested_projects(self):
        for name in ("IntegralRecovery", "PolarizationPrices", "GramIdentifiability",
                     "CyclicObservability", "ResponseSpectrum", "RecoveryRates"):
            project = self.root / "PLDRGeometryExtensions" / name
            project.mkdir(parents=True)
            (project / "Challenge.lean").write_bytes(self.header)
            (project / "comparator.json").write_text("{}")
        manuscript = self.root / "PLDRGeometry.lean"
        scan = scanner["check_repository"]
        with contextlib.redirect_stdout(io.StringIO()):
            manuscript.write_text("import Mathlib\n")
            self.assertEqual(scan(self.root), 1)
            manuscript.write_bytes(self.header)
            self.assertEqual(scan(self.root), 0)
            (project / "comparator.json").unlink()
            self.assertEqual(scan(self.root), 1)

    def test_limits(self):
        for ending in [b"\n", b"\r\n"]:
            full = (self.header + b"--\n"*997 + b"--").replace(b"\n", ending)
            self.assertEqual(self.lint(full), 0)
            self.assertEqual(self.lint(full+ending+b"--"), 1)
        data = (self.header+b"--").ljust(102400)
        self.assertEqual(self.lint(data), 0)
        self.assertEqual(self.lint(data+b"x"), 1)
        self.assertEqual(self.lint(self.header+b"import Solution\n"), 1)
        self.assertEqual(self.lint(b"public import Mathlib\n"), 1)
        proof = self.root / "Generated.lean"
        proof.write_bytes(b"module\n"+9999*b"--\n")
        self.assertEqual(self.lint(self.header), 0)
        with proof.open("ab") as f:
            f.write(b"--")
        self.assertEqual(self.lint(self.header), 1)
        (self.root / "Alias.lean").symlink_to(self.challenge)
        proof.write_bytes(b"module\n")
        self.assertEqual(self.lint(self.header), 1)

    def test_render(self):
        (self.root / "Challenge").mkdir()
        (self.root / "Challenge/index.html").touch()
        with (self.root / "asset.js").open("wb") as f, contextlib.redirect_stdout(io.StringIO()):
            f.truncate(LIMIT)
            check_files(self.root)
            f.truncate(LIMIT+1)
            self.assertRaises(ValueError, check_files, self.root)

    def test_metadata(self):
        cfg = (ROOT / "comparator.json").read_text()
        (self.root / "comparator.json").write_text(cfg)
        doc = yaml.safe_load((ROOT / "formalization.yaml").read_text())
        path = self.root / "formalization.yaml"
        rows = doc["alignment"]["statements"]
        for bad in [rows[1:], rows + rows[:1], [dict(rows[0], lean="No.suchName"), *rows[1:]]]:
            doc["alignment"]["statements"] = bad
            path.write_text(yaml.safe_dump(doc))
            self.assertRaises(ValueError, validate, self.root)
        doc["alignment"]["statements"] = rows
        good = yaml.safe_dump(doc)
        path.write_text(good + "version: v0.4\n")
        self.assertRaises(ValueError, validate, self.root)
        path.write_text(good)
        validate(self.root)
        (self.root / "comparator.json").write_text(cfg.replace("{", '{"solution_module":"X",', 1))
        self.assertRaises(ValueError, validate, self.root)

    def test_duplicate_evidence(self):
        expected = {"Test.claim": "Solution"}
        good = "OWNER Test.claim Solution\n'Test.claim' does not depend on any axioms\n"
        self.assertEqual(axioms["audit"](good, expected), {"Test.claim": []})
        for extra in ["OWNER Test.claim Solution", "OWNER Test.claim Wrong",
                      "'Test.claim' depends on axioms: [sorryAx]",
                      "'Test.claim' does not depend on any axioms",
                      "'Test.other' depends on axioms: [propext]", "OWNER malformed"]:
            for text in [good + extra + "\n", extra + "\n" + good]:
                self.assertRaises(ValueError, axioms["audit"], text, expected)

    def test_axioms(self):
        expected = {"Test.claim": "Solution"}
        for bad in ["", "sorryAx", "My.custom", "Lean.ofReduceBool"]:
            report = "OWNER Test.claim Solution\n"
            if bad:
                report += f"'Test.claim' depends on axioms: [{bad}]\n"
            self.assertRaises(ValueError, axioms["audit"], report, expected)
        (self.root / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        (self.root / "lakefile.toml").write_text('name = "AuditTest"\n')
        lib = self.root / ".lake/build/lib/lean"
        lib.mkdir(parents=True)
        for proof in ["trivial", "sorry"]:
            (self.root / "Solution.lean").write_text(f"import Lean\ntheorem Test.claim : True := by {proof}\n")
            subprocess.run(["lean", "-o", lib / "Solution.olean", "Solution.lean"], cwd=self.root, check=True)
            with contextlib.redirect_stdout(io.StringIO()):
                if proof == "trivial":
                    axioms["inspect"](expected, self.root)
                    with self.assertRaisesRegex(ValueError, "module"):
                        axioms["inspect"]({"Test.claim": "Wrong"}, self.root)
                else:
                    with self.assertRaisesRegex(ValueError, "sorryAx"):
                        axioms["inspect"](expected, self.root)


if __name__ == "__main__":
    unittest.main()
