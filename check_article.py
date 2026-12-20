"""Run the complete article correspondence check from the repository root."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

PDF_SHA256 = "28e4a545ab87108540352b293d4ebe9d0ec62de6629794cf8f07e72753e4a48f"
EXPECTED_TESTS = 47


def check_result(result):
    if not result.wasSuccessful() or result.skipped or result.testsRun != EXPECTED_TESTS:
        raise SystemExit(f"Expected {EXPECTED_TESTS} passing tests, ran {result.testsRun}, "
                         f"skipped {len(result.skipped)}")


def main():
    pdf = os.environ.get("PLDR_MANUSCRIPT_PDF")
    if not pdf or not Path(pdf).is_file():
        raise SystemExit("Set PLDR_MANUSCRIPT_PDF to the arXiv v1 PDF")
    path = Path(pdf).resolve()
    if hashlib.sha256(path.read_bytes()).hexdigest() != PDF_SHA256:
        raise SystemExit("Wrong SHA-256 for arXiv:2612.25854v1")
    if shutil.which("pdftotext") is None:
        raise SystemExit("Install Poppler's pdftotext")
    # The test module reads this variable at import time.
    os.environ["PLDR_MANUSCRIPT_PDF"] = str(path)
    os.chdir(Path(__file__).resolve().parent)
    subprocess.run([sys.executable, "verify_correspondence.py", "--pdf", str(path)], check=True)
    suite = unittest.defaultTestLoader.loadTestsFromNames(["test_correspondence", "test_certificates"])
    check_result(unittest.TextTestRunner(verbosity=2).run(suite))


if __name__ == "__main__":
    main()
