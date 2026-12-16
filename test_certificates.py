"""Failure controls for standalone certificate checks. Run with python3 -m unittest test_certificates."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent
# Correct number and order of primes, but deliberately false determinants.
ZERO_KERNEL = """#!/usr/bin/env python3
import sys
rows = [f"{p.strip()} 0 0 0 0" for p in sys.stdin]
"""
MODES = ((), ("-O",), ("-OO",))


def invoke(script, flags, *args):
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    return subprocess.run([sys.executable, "-B", *flags, str(ROOT / script), *args],
                          cwd=ROOT, env=env, text=True, capture_output=True, timeout=60)


class CertificateTests(unittest.TestCase):
    def test_bad_residues_and_transcripts(self):
        # A failed import or missing executable must not count as a successful test.
        cases = (
            ("", "Residue mismatch for n=2, singular=False, p=2"),
            ("rows.pop()", "Expected 6 prime rows, received 5"),
            ("rows.append(rows[-1])", "Expected 6 prime rows, received 7"),
            ("rows[0] = '2 0 0 0'", "expected a prime and 4 residues"),
            ("rows[0] = '2 0 x 0 0'", "noninteger field"),
            ("rows.reverse()", "expected prime 2"),
            ("rows[0] = '2 0 0 2 0'", "residue outside [0, 2)"),
        )
        with tempfile.TemporaryDirectory() as d:
            stub = Path(d) / "false_residues"
            for change, reason in cases:
                stub.write_text(ZERO_KERNEL + change + "\nprint(*rows, sep='\\n')\n")
                stub.chmod(0o700)
                for flags in MODES:
                    with self.subTest(change=change, flags=flags):
                        result = invoke("check_modular.py", flags, stub)
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn(reason, result.stderr)
                        self.assertNotIn("modular checks", result.stdout)

    def test_assertion_dependent_scripts_refuse_optimization(self):
        scripts = ("bridge_optimum.py", "check_masks.py", "check_proofs.py",
                   "check_response.py", "verify_examples.py", "pilot/summarize.py",
                   "pilot/check_directions.py", "pilot/check_intervention.py",
                   "pilot/check_offsets.py", "pilot/check_outputs.py", "pilot/check_panels.py",
                   "pilot/check_prefix.py", "pilot/check_readout.py", "pilot/check_row_kernel.py")
        for script in scripts:
            for flags in MODES[1:]:
                with self.subTest(script=script, flags=flags):
                    result = invoke(script, flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("RuntimeError: Run with assertions enabled.", result.stderr)
                    self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
