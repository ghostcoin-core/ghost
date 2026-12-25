"""Offline regressions for the verification scripts. No compiler or node needed."""

import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent


def load(script):
    spec = importlib.util.spec_from_file_location("verification", HERE / script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class VerificationTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def test_lean_source(self):
        coverage = load("check-coverage.py")
        coverage.ROOT = coverage.VERIF = self.work
        source = self.work / "Sample.lean"
        source.write_text('''namespace A
def text := "line
sorry
/-"
end
namespace B
section
/- outer /- inner -/ sorry -/
@[simp] theorem/- note -/first : True := by trivial
end
section Named
lemma second' : True := by trivial
end Named
#print axioms second'
end
''')
        stats = coverage.scan_lean_packages()["(root)"]
        self.assertEqual(stats["theorems"], 2)
        self.assertEqual(stats["printed"], {"second'", "B.second'"})
        for package in ("security", "starkmath", "txpool"):
            checker = load(f"{package}/check.py")
            strip = checker.strip_lean_comments if package == "starkmath" else checker.strip_comments
            self.assertNotIn("sorry", strip(source.read_text()))
            self.assertIn("sorry", strip('"--" /- comment -/ sorry -- ignored'))
        openings = load("check-openings.py")
        self.assertEqual(openings.check_axioms("'B.second'' does not depend on any axioms", "B"),
                         {"B.second'"})
        with self.assertRaises(SystemExit):
            openings.check_axioms("'B.second'' does not depend on any axioms extra", "B")

    def test_lean_double_quote_character(self):
        coverage = load("check-coverage.py")
        coverage.ROOT = coverage.VERIF = self.work
        source = self.work / "Sample.lean"
        code = '''def quote : Char := '"'
theorem sample : True := by sorry
#print axioms sample
'''
        source.write_text(code)
        with self.assertRaisesRegex(SystemExit, r"forbidden 'sorry' in Sample\.lean:2"):
            coverage.scan_lean_packages()
        source.write_text(code.replace("sorry", "trivial"))
        stats = coverage.scan_lean_packages()["(root)"]
        self.assertEqual(stats["theorems"], 1)
        self.assertEqual(stats["printed"], {"sample"})

    def test_lean_raw_strings(self):
        coverage = load("check-coverage.py")
        coverage.ROOT = coverage.VERIF = self.work
        source = self.work / "Sample.lean"
        for literal in ('r#"a"b"#', 'r##"a"#\nsorry /- "##'):
            with self.subTest(literal=literal):
                source.write_text(f"def msg := {literal}\ntheorem sample : True := by trivial\n#print axioms sample")
                stats = coverage.scan_lean_packages()["(root)"]
                self.assertEqual(stats["theorems"], 1)
                self.assertEqual(stats["printed"], {"sample"})

    def test_coverage_inputs(self):
        coverage = load("check-coverage.py")
        coverage.CI_WORKFLOW = self.work / "workflow"
        coverage.CI_WORKFLOW.write_text("jobs: # list\n  one:\n# comment\n  two: # job\nend:\n  other:\n")
        self.assertEqual(coverage.parse_ci_jobs(), {"one", "two"})
        coverage.VERIF = self.work
        coverage.NODE_COMMIT_PATH = self.work / "commit"
        coverage.NODE_COMMIT_PATH.write_text("sample")
        coverage.COVERAGE_PATH = self.work / "coverage"
        coverage.COVERAGE_PATH.write_text(json.dumps({
            "node_commit": "sample", "packages": [{"name": "(root)"}] * 2,
        }))
        with patch.object(sys, "argv", ["check-coverage.py"]), self.assertRaisesRegex(SystemExit, "duplicate"):
            coverage.main()

    def test_client_tags_after_test_items(self):
        client = load("clientcrypto/project.py")
        client.ROOT = self.work
        src = self.work / "client/src"
        src.mkdir(parents=True)
        (src / "sample.rs").write_text('''#[cfg(test)]
fn helper() -> [u8; 1] { if true { let _ = "ghost/test"; } [0] }
const LABEL: &str = "ghost/one";
#[cfg(test)] mod tests { const X: &str = "}"; }
const MORE: &[u8] = b"ghost/two";
''')
        self.assertEqual(client.scan_client_domain_tags(), {"ghost/one", "ghost/two"})

    def test_independent_references(self):
        for package, prefix in (("clientcrypto", "ClientCrypto"), ("randomx", "RandomX")):
            project = load(f"{package}/project.py")
            project.HERE = self.work
            project.PINS = {}
            for suffix in ("Layout", "Rows"):
                (self.work / f"{prefix}{suffix}.lean").write_text("reference")
            args = (self.work,) if package == "clientcrypto" else (self.work, self.work)
            with patch.object(project.subprocess, "run") as run, self.assertRaises(SystemExit):
                project.project(*args)
            run.assert_not_called()
            self.assertEqual((self.work / f"{prefix}Layout.lean").read_text(), "reference")
        project = load("starkmath/project.py")
        project.HERE = self.work
        project.PINS = {}
        project.render_params = lambda files: b"changed"
        reference = self.work / "StarkParams.lean"
        reference.write_bytes(b"reference")
        with self.assertRaises(SystemExit):
            project.project(self.work)
        self.assertEqual(reference.read_bytes(), b"reference")

    def test_clock_profiles(self):
        clock = load("clock/project.py")
        rows = [f"row {p} {i} {max(0, i-1)} {i} 0 0 0 1 1".split()
                for p in range(2) for i in range(46)]
        times = [[f"time {p} 0 {i} 0 accept".split() for i in range(14)] for p in range(2)]
        records = rows + times[0] + times[1]
        self.assertEqual(clock.rows(self.work, records), (88, 28))
        with self.assertRaises(SystemExit):
            clock.rows(self.work, rows + times[0])
        records[-1][-1] = "future"
        with self.assertRaises(SystemExit):
            clock.rows(self.work, records)
        records[-1][-1] = "accept"
        records[2][3] = "0"
        with self.assertRaises(SystemExit):
            clock.rows(self.work, records)

    def test_obligation_names(self):
        project = load("starkmath/project.py")
        files = {name: (project.ROOT / name).read_text() for name in project.PINS}
        key = "docs/scale/bundle-security.md"
        doc = files[key]
        names = list(project.OBLIGATIONS)
        rows = [f"| {name} | open | sample | sample |" for name in names]
        rows[0] = rows[0].replace("| open |", "| closed |")
        start = doc.index("## Proof obligations")
        end = doc.index("## Obligations no theorem covers", start)
        files[key] = doc[:start] + "## Proof obligations\n" + "\n".join(reversed(rows)) + "\n" + doc[end:]
        rendered = project.render_params(files)
        self.assertIn(b"OB_RECURSION_IN_QROM_OPEN : Bool := false", rendered)
        self.assertIn(b"OB_THREE_LAYER_EXTRACTION_OPEN : Bool := true", rendered)
        with self.assertRaises(SystemExit):
            project.parse_obligations(files[key].replace(names[0], names[1]))

    def test_snapshot_index(self):
        lookup = load("lookup/project.py")
        path = self.work / "rows"
        path.write_text("0 0 0 0 0 0 0\n1 0 0 0 0 0 0\n-1 1 5 0 0 0 0\n")
        with self.assertRaisesRegex(SystemExit, "snapshot index"):
            lookup.arrays(path)


if __name__ == "__main__":
    unittest.main()
