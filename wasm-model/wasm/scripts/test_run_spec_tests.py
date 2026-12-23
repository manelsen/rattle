# Copyright 2026 Open Rattle Contributors
# SPDX-License-Identifier: Apache-2.0
"""Regression tests for the spec runner's process exit status."""
import contextlib
import io
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import run_spec_tests


class RunnerStatusTest(unittest.TestCase):
    def run_suite(self, files, responses):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            suite = root / "suite"
            suite.mkdir()
            for name in files:
                (suite / name).touch()
            tools = root / "wasm-tools"
            runner = root / "wasm-run"
            tools.touch()
            runner.touch()
            args = ["run_spec_tests.py", str(suite), "--wasm-tools", str(tools),
                    "--wasm-run", str(runner)]
            output = io.StringIO()
            with patch("sys.argv", args), patch.object(
                run_spec_tests.subprocess, "run", side_effect=responses
            ) as command, contextlib.redirect_stdout(output):
                status = run_spec_tests.main()
            self.assertEqual(command.call_count, len(responses))
            return status, output.getvalue()

    def test_conversion_failure_is_not_a_pass(self):
        status, output = self.run_suite(
            ["core.wast", "other.wast"],
            [
                subprocess.CompletedProcess([], 1, "", "cannot convert"),
                subprocess.CompletedProcess([], 0, "", ""),
                subprocess.CompletedProcess([], 0, "SUMMARY passed=1 failed=0 skipped=0", ""),
            ],
        )
        self.assertEqual(status, 1)
        self.assertIn("CONV_FAIL core.wast: cannot convert", output)
        self.assertIn("files_conv_failed=1 passed=1 failed=0", output)

    def test_intentional_skip_is_not_an_error(self):
        status, output = self.run_suite(
            ["core.wast", "simd_example.wast"],
            [
                subprocess.CompletedProcess([], 0, "", ""),
                subprocess.CompletedProcess([], 0, "SUMMARY passed=1 failed=0 skipped=0", ""),
            ],
        )
        self.assertEqual(status, 0)
        self.assertIn("files_run=1 files_skipped=1 files_conv_failed=0", output)

    def test_assertion_failure_is_an_error(self):
        status, output = self.run_suite(
            ["core.wast"],
            [
                subprocess.CompletedProcess([], 0, "", ""),
                subprocess.CompletedProcess([], 1, "SUMMARY passed=0 failed=1 skipped=0", ""),
            ],
        )
        self.assertEqual(status, 1)
        self.assertIn("failed=1", output)


if __name__ == "__main__":
    unittest.main()
