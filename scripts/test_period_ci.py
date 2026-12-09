#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Unit tests for ``scripts/period_ci.py``."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import period_ci  # noqa: E402


def _git(repo: Path, *args: str) -> str:
    res = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        check=True,
    )
    return res.stdout.strip()


def _init_repo(repo: Path) -> None:
    _git(repo, "init", "-b", "main")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    (repo / "README.md").write_text("# Period Repo\n", encoding="utf-8")
    _git(repo, "add", ".")
    _git(repo, "commit", "-m", "init")


def _write_paper_files(repo: Path, rel: str, mod_id: str) -> Path:
    pkg = repo / rel
    (pkg / "Papers" / mod_id).mkdir(parents=True, exist_ok=True)
    (pkg / "lakefile.toml").write_text(f'name = "{mod_id}"\n', encoding="utf-8")
    (pkg / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (pkg / "README.md").write_text("# Paper\n", encoding="utf-8")
    (pkg / "formalization.yaml").write_text("version: 'v0.4'\n", encoding="utf-8")
    (pkg / "Papers" / mod_id / "Basic.lean").write_text(
        f"module\nnamespace Papers.{mod_id}\nend Papers.{mod_id}\n",
        encoding="utf-8",
    )
    return pkg


def _add_paper(repo: Path, rel: str, mod_id: str, *, commit_msg: str) -> str:
    _write_paper_files(repo, rel, mod_id)
    _git(repo, "add", ".")
    _git(repo, "commit", "-m", commit_msg)
    return _git(repo, "rev-parse", "HEAD")


def _parse_gh_out(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            out[k] = v
    return out


class PeriodCiTest(unittest.TestCase):
    def test_push_multi_commit_discovers_all_papers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            _init_repo(repo)
            before = _git(repo, "rev-parse", "HEAD")

            _add_paper(repo, "arxiv/2601.00001", "arxiv_2601_00001", commit_msg="add paper 1")
            head = _add_paper(repo, "other/demo-work", "demo_work", commit_msg="add paper 2")

            gh_out = Path(tmp) / "gh_out.txt"
            rc = period_ci.main([
                "detect",
                "--repo", str(repo),
                "--event", "push",
                "--before", before,
                "--head", head,
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            parsed = _parse_gh_out(gh_out)
            self.assertEqual(parsed["has_papers"], "true")
            self.assertEqual(json.loads(parsed["papers"]), ["arxiv/2601.00001", "other/demo-work"])

    def test_root_commit_and_zero_sha_push(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            _git(repo, "init", "-b", "main")
            _git(repo, "config", "user.email", "test@example.com")
            _git(repo, "config", "user.name", "Test")
            _add_paper(repo, "arxiv/2601.00001", "arxiv_2601_00001", commit_msg="initial paper")

            gh_out = Path(tmp) / "gh_out.txt"
            rc = period_ci.main([
                "detect",
                "--repo", str(repo),
                "--event", "push",
                "--before", "0" * 40,
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(_parse_gh_out(gh_out)["papers"]), ["arxiv/2601.00001"])

    def test_pull_request_merge_commit_discovers_only_touched_paper(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            _init_repo(repo)
            _add_paper(repo, "arxiv/2601.00001", "arxiv_2601_00001", commit_msg="existing paper")

            _git(repo, "checkout", "-b", "pr-branch")
            _add_paper(repo, "arxiv/2601.00002", "arxiv_2601_00002", commit_msg="pr commit 1")
            (repo / "arxiv/2601.00002/README.md").write_text("# Updated\n", encoding="utf-8")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "pr commit 2")

            _git(repo, "checkout", "main")
            _git(repo, "merge", "--no-ff", "pr-branch", "-m", "merge PR")

            gh_out = Path(tmp) / "gh_out.txt"
            rc = period_ci.main([
                "detect",
                "--repo", str(repo),
                "--event", "pull_request",
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(_parse_gh_out(gh_out)["papers"]), ["arxiv/2601.00002"])

    def test_deleted_and_renamed_papers_and_non_ascii_paths(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            _init_repo(repo)
            _add_paper(repo, "arxiv/2601.00001", "arxiv_2601_00001", commit_msg="add paper 1")
            _add_paper(repo, "other/caf\u00e9 paper", "cafe_paper", commit_msg="add unicode space paper")

            # Delete paper 1, rename unicode paper, and touch .github while github/lakefile.toml exists.
            _write_paper_files(repo, "github", "github_pkg")
            _git(repo, "add", "github")
            _git(repo, "commit", "-m", "add decoy github dir")

            shutil.rmtree(repo / "arxiv/2601.00001")
            (repo / ".github/workflows").mkdir(parents=True, exist_ok=True)
            (repo / ".github/workflows/ci.yml").write_text("name: test\n", encoding="utf-8")
            (repo / "other/caf\u00e9 paper/README.md").write_text("# Edited\n", encoding="utf-8")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-m", "delete p1, edit unicode, edit .github")

            gh_out = Path(tmp) / "gh_out.txt"
            rc = period_ci.main([
                "detect",
                "--repo", str(repo),
                "--event", "pull_request",
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(_parse_gh_out(gh_out)["papers"]), ["other/caf\u00e9 paper"])

    def test_non_paper_change_emits_empty(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            _init_repo(repo)
            (repo / "README.md").write_text("# Updated\n", encoding="utf-8")
            _git(repo, "add", "README.md")
            _git(repo, "commit", "-m", "docs")

            gh_out = Path(tmp) / "gh_out.txt"
            rc = period_ci.main([
                "detect",
                "--repo", str(repo),
                "--event", "pull_request",
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            parsed = _parse_gh_out(gh_out)
            self.assertEqual(parsed["has_papers"], "false")
            self.assertEqual(json.loads(parsed["papers"]), [])

    def test_workflow_dispatch_validation_and_normalization(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            _init_repo(repo)
            _add_paper(repo, "journals/toc-v022a004", "toc_v022a004", commit_msg="add journal paper")

            gh_out = Path(tmp) / "gh_out.txt"
            rc = period_ci.main([
                "detect",
                "--repo", str(repo),
                "--event", "workflow_dispatch",
                "--paper-dir", "./journals/toc-v022a004/",
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(_parse_gh_out(gh_out)["papers"]), ["journals/toc-v022a004"])

            for bad in ("arxiv/does-not-exist", "../escape", "--no-cone/foo", "arxiv/bad\nline"):
                self.assertEqual(
                    period_ci.main([
                        "detect",
                        "--repo", str(repo),
                        "--event", "workflow_dispatch",
                        f"--paper-dir={bad}",
                    ]),
                    1,
                    msg=f"expected failure for {bad!r}",
                )

    def test_matrix_limit_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            _init_repo(repo)
            _add_paper(repo, "arxiv/2601.00001", "arxiv_2601_00001", commit_msg="p1")
            _add_paper(repo, "arxiv/2601.00002", "arxiv_2601_00002", commit_msg="p2")

            with mock.patch.object(period_ci, "MAX_MATRIX_PAPERS", 1):
                rc = period_ci.main([
                    "detect",
                    "--repo", str(repo),
                    "--event", "push",
                    "--before", _git(repo, "rev-parse", "HEAD~2"),
                ])
            self.assertEqual(rc, 1)

    def test_check_static_errors_and_hidden_dir_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = Path(tmp) / "arxiv/2601.00001"
            (pkg / "Papers" / "arxiv_2601_00001").mkdir(parents=True)
            (pkg / "Papers" / ".hidden").mkdir(parents=True)
            (pkg / "lakefile.toml").write_text('name = "x"\n', encoding="utf-8")

            # Missing required files.
            self.assertEqual(period_ci.main(["check-static", "--paper-dir", str(pkg)]), 1)

            (pkg / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (pkg / "formalization.yaml").write_text("version: 'v0.4'\n", encoding="utf-8")
            (pkg / "README.md").write_text("# Paper\n", encoding="utf-8")

            # Empty Papers/<mod_id>/ (no .lean files).
            with mock.patch.object(period_ci, "_run_checked", return_value=0):
                self.assertEqual(period_ci.main(["check-static", "--paper-dir", str(pkg)]), 1)

            # Umbrella file rejected.
            (pkg / "Papers" / "arxiv_2601_00001.lean").write_text("module\n", encoding="utf-8")
            self.assertEqual(period_ci.main(["check-static", "--paper-dir", str(pkg)]), 1)
            (pkg / "Papers" / "arxiv_2601_00001.lean").unlink()

            # Happy path skips .hidden and runs all 3 static tools.
            (pkg / "Papers" / "arxiv_2601_00001" / "Basic.lean").write_text("module\n", encoding="utf-8")
            seen: list[list[str]] = []

            def fake_run(cmd: list[str], *, cwd: Path) -> int:
                seen.append([Path(cmd[1]).name, *cmd[2:]])
                return 0

            with mock.patch.object(period_ci, "_run_checked", side_effect=fake_run):
                self.assertEqual(period_ci.main(["check-static", "--paper-dir", str(pkg)]), 0)
            self.assertEqual(
                seen,
                [
                    ["formalization_yaml.py", "validate", "formalization.yaml"],
                    ["check_source_options.py", "Papers/arxiv_2601_00001"],
                    ["fix_lean_lint.py", "--check", "Papers/arxiv_2601_00001"],
                ],
            )

    def test_audit_builds_meta_linters_and_propagates_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = Path(tmp) / "arxiv/2601.00001"
            (pkg / "Papers" / "arxiv_2601_00001").mkdir(parents=True)
            (pkg / "Papers" / ".hidden").mkdir(parents=True)

            seen: list[list[str]] = []

            def fake_ok(cmd: list[str], *, cwd: Path) -> int:
                seen.append(list(cmd))
                return 0

            with mock.patch.object(period_ci, "_run_checked", side_effect=fake_ok):
                self.assertEqual(period_ci.main(["audit", "--paper-dir", str(pkg)]), 0)
            self.assertEqual(
                seen,
                [
                    ["lake", "build", "--no-ansi", "-q"],
                    ["lake", "build", "--no-ansi", "-q", "PaperLib.Meta.Linters"],
                    ["lake", "exe", "runLinter", "--no-build", "Papers.arxiv_2601_00001"],
                    ["lake", "exe", "module-system", "Papers.arxiv_2601_00001"],
                    ["lake", "exe", "axioms", "--root", "Papers"],
                ],
            )

            # Failure stops immediately.
            calls: list[list[str]] = []

            def fake_fail(cmd: list[str], *, cwd: Path) -> int:
                calls.append(list(cmd))
                return 1 if "runLinter" in cmd else 0

            with mock.patch.object(period_ci, "_run_checked", side_effect=fake_fail):
                self.assertEqual(period_ci.main(["audit", "--paper-dir", str(pkg)]), 1)
            self.assertEqual(len(calls), 3)


if __name__ == "__main__":
    unittest.main()
