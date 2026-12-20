"""Guard against a partial article check being reported as a full pass."""
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_article


class ArticleChecks(unittest.TestCase):
    def test_bad_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "v1.pdf"
            with patch.dict(os.environ, {"PLDR_MANUSCRIPT_PDF": str(path)}):
                with self.assertRaisesRegex(SystemExit, "Set PLDR_MANUSCRIPT_PDF"):
                    check_article.main()
                path.write_bytes(b"wrong file")
                with self.assertRaisesRegex(SystemExit, "SHA-256"):
                    check_article.main()

    def test_incomplete_suite(self):
        result = unittest.TestResult()
        result.testsRun = check_article.EXPECTED_TESTS - 1
        with self.assertRaises(SystemExit):
            check_article.check_result(result)
        result.testsRun += 1
        check_article.check_result(result)
        result.addSkip(self, "forced skip")
        with self.assertRaisesRegex(SystemExit, "skipped 1"):
            check_article.check_result(result)
        result.skipped.clear()
        result.failures.append((self, "forced failure"))
        with self.assertRaises(SystemExit):
            check_article.check_result(result)
