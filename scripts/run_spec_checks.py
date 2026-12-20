"""Run the reference calculations and all their regression tests, even after a gap."""

import subprocess
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
# Minimum executed cases, so a missing module or an empty suite cannot pass.
CASES = {
    "chain_figures": 12,
    "commitment_vectors": 47,
    "decision_0004": 25,
    "decision_0005": 32,
    "private_reveal_policies": 33,
    "private_transaction": 64,
    "proof_statements": 36,
    "trees_and_headers": 79,
}


def main():
    failed = []
    for name, minimum in CASES.items():
        script = f"check_{name}.py"
        print(f"Checking {name}", flush=True)
        run = subprocess.run([sys.executable, "-B", str(HERE / script)], cwd=HERE.parent)
        if run.returncode:
            failed.append(script)
        suite = unittest.defaultTestLoader.discover(str(HERE), pattern="test_" + script)
        result = unittest.TextTestRunner(buffer=True).run(suite)
        if not result.wasSuccessful() or result.skipped or result.testsRun < minimum:
            failed.append(f"test_{script} (need at least {minimum} tests and no skips)")
    if failed:
        print("Failed checks", *failed, sep="\n", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
