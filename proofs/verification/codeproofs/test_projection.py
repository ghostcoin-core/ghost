import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check
import project


class ProjectionTests(unittest.TestCase):
    def test_unicode_separator_does_not_end_line_comment(self):
        example = "example : True := by trivial"
        for newline in ("\n", "\r\n", "\r"):
            with self.subTest(newline=newline):
                source = f"-- note\u2028sorry{newline}{example}"
                expected = [(1, ""), (2, example)]
                self.assertEqual(check.scan_lean(source), expected)
                self.assertEqual(check.scan_lean(source + newline), expected)

    def test_nested_comments_preserve_lines_and_token_boundaries(self):
        with tempfile.TemporaryDirectory(dir=project.HERE) as tmp:
            path = Path(tmp) / "Example.lean"
            path.write_text("a/- /- nested -/\n-/b\nx/- note -/sorry", encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "Example.lean:3"):
                check.check_no_forbidden_tokens(path)

    def test_quoted_delimiters_and_escapes(self):
        code = r'def s := "-- /- \" -/ --" ++ "ok" '
        self.assertEqual(check.strip_lean_comments(code + "-- comment"), code)

    def test_forbidden_token_after_literal(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Example.lean"
            for literal in ("""'"'""", 'r#"a"sorry"#'):
                with self.subTest(literal=literal):
                    path.write_text(f"def value := {literal}\nexample : True := by sorry")
                    with self.assertRaisesRegex(SystemExit, r"Forbidden token 'sorry' in Example\.lean:2"):
                        check.check_no_forbidden_tokens(path)

    def test_missing_recording_cannot_reuse_previous_output(self):
        with tempfile.TemporaryDirectory(dir=project.HERE) as tmp, patch("project.subprocess.run"):
            work = Path(tmp)
            (work / "go_observations.txt").write_text("old", encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "no observation file"):
                project.run_go_differential(work, work)

    def test_reference_directory_rejected_before_extraction(self):
        with patch("project.verify_pins", side_effect=AssertionError):
            for flags in ([], ["--write"]):
                with self.assertRaisesRegex(SystemExit, "work directory"):
                    project.main([".", str(project.HERE / ".." / project.HERE.name), *flags])

    def test_forbidden_tokens_in_strings_are_ignored(self):
        with tempfile.TemporaryDirectory(dir=project.HERE) as tmp:
            path = Path(tmp) / "Example.lean"
            code = 'def message := "-- sorry"\n' + r'def s := "\" admit /- axiom"'
            path.write_text(code, encoding="utf-8")
            check.check_no_forbidden_tokens(path)
            path.write_text(code + "\nexample : True := by sorry", encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "Example.lean:3"):
                check.check_no_forbidden_tokens(path)
