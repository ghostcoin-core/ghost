"""Compare coin and data lookups in the pinned node and wallet."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = {
    "client/src/lookup.rs": "d0453fa2a9f775840b677320c331a2ab21ef2fdbada28b38e183753c14f80cdf",
    "client/tests/lookup_index.rs": "0d5bd325530fcbd3a7acf4f77c2553341151e90c59a066560435e04a26e23945",
}
NODE = {
    "core/ghosttree/lookup.go": "aabeee3101f4a43bd398147395cc05bc9d8fca862e240340ebac99dbbff64fcd",
    "core/ghosttree/indexedset.go": "ef721ea46ed4b249c2b59f8f2fb54c4436db50bb9e89787eea2baad6b9fa632a",
    "core/ghosttree/tree.go": "4e08c804607b4a07dff1026d14cbedc292d489ddd7eff8f6e725d5c016fc94f8",
    "core/ghosttree/lookup_golden_test.go": "8e4ac75b295cf46125970194fa1a8ac16aa0d99642255a837ae95862121a0c18",
}


def arrays(path):
    states = []
    for line in path.read_text().splitlines():
        n, j, t, p, u, q, dest = map(int, line.split())
        if not 0 <= n <= len(states):
            raise SystemExit("Unexpected snapshot index")
        if n == len(states):
            states.append([])
        if j != len(states[n]):
            raise SystemExit("Unexpected index")
        states[n].append((t, p, u, q, dest))
    if len(states) != 13 or any(len(s) != i + 1 for i, s in enumerate(states)):
        raise SystemExit("Unexpected lookup dimensions")
    lines = ["-- Recorded at the node after each insertion.", "namespace Ghost.Lookup", "",
             "abbrev Fields := Nat × Nat × Nat × Nat × Nat", "",
             "def snapshots : List (List Fields) := ["]
    for rows in states:
        lines.append("  [" + ",\n   ".join(map(str, rows)) + "],")
    lines[-1] = lines[-1][:-1] + "]"
    return "\n".join(lines) + "\n\nend Ghost.Lookup\n"


def project(node, work):
    for root, files in ((node, NODE), (HERE.parents[2], CLIENT)):
        for name, digest in files.items():
            if sha256((root / name).read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Review the authenticated lookup mapping of {name}")
    work.mkdir()
    test = node / "core/ghosttree/wallet_proof_test.go"
    if test.exists():
        raise SystemExit("Lookup overlay already present")
    overlay = work / "lookup.json"
    overlay.write_text(json.dumps({"Replace": {str(test): str(HERE / "record_test.go")}}))
    observations = work / "observations.txt"
    states = work / "states"
    names = ["WalletLookupProofs", "LookupIndexGolden", "LookupWitnessGolden"]
    result = subprocess.run(
        ["go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", str(overlay),
         "-run", "^Test(" + "|".join(names) + ")$", "./core/ghosttree"], cwd=node, text=True,
        stdout=subprocess.PIPE, env=dict(os.environ, LOOKUP_OBSERVATIONS=str(observations),
                                        LOOKUP_STATES=str(states)))
    print(result.stdout, end="")
    result.check_returncode()
    for name in names:
        if f"--- PASS: Test{name} (" not in result.stdout:
            raise SystemExit(f"No lookup test result for {name}")
    if observations.read_bytes() != (HERE / observations.name).read_bytes():
        raise SystemExit("Lookup roots or witness bytes changed")
    rows = work / "LookupSamples.lean"
    rows.write_text(arrays(states))
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Lookup locations changed")


if __name__ == "__main__":
    project(*(Path(x).resolve() for x in sys.argv[1:]))
