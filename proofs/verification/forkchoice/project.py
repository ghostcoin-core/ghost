"""Rebuild the fork decision and traces from the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/forkchoice.go": "86093f8c6592b84dea6600749ae8f1747491e6e3e140563b04f600ae90c65d3d",
    "params/ghost/profile.go": "25b853c1d119e1aac4d7b79531176941eb8729161b0d2e5e2e743c853888306a",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
}


def controls(work, exe, source, profile, result):
    # Exercise the AST reader independently of the file digests. Three
    # new projections go through separate negative Lean checks.
    for tag, path, before, after in (
        ("Work", source, "externTd.Cmp(localTD) > 0", "externTd.Cmp(localTD) < 0"),
        ("Short", source, "externNum < localNum", "externNum > localNum"),
        ("Height", source, "externNum == localNum", "externNum != localNum"),
        ("Read", source, "GetTd(extern.Hash(),", "GetTd(current.Hash(),"),
        ("HeightKey", source, "GetTd(current.Hash(), current.Number", "GetTd(current.Hash(), extern.Number"),
        ("Missing", source, "localTD == nil || externTd == nil", "localTD == nil && externTd == nil"),
        ("Equal", source, "tie := externTd.Cmp(localTD) == 0", "tie := externTd.Cmp(localTD) != 0"),
        ("Order", source, "f.preserve(current), f.preserve(extern)", "f.preserve(extern), f.preserve(current)"),
        ("Retain", source, "reorg = !currentPreserve", "reorg = currentPreserve"),
        ("Draw", source, "f.rand.Float64() < 0.5", "f.rand.Float64() <= 0.5"),
        ("Disabled", source, "if !f.chain.Config().IsEnabled(", "if f.chain.Config().IsEnabled("),
        ("Terminal", profile, "TotalDifficulty() != nil", "TotalDifficulty() == nil"),
        ("Profile", profile, "if set(c.GetECBP1100Transition())", "if !set(c.GetECBP1100Transition())"),
        ("Result", profile, "if len(off) > 0", "if len(off) > 1"),
    ):
        text = path.read_text()
        if text.count(before) != 1:
            raise SystemExit(f"Review fork choice source control {tag}")
        changed = work / f"Changed{tag}.go"
        changed.write_text(text.replace(before, after))
        paths = [changed if p == path else p for p in (source, profile)]
        trial = subprocess.run([exe, *paths], capture_output=True, check=False)
        if tag in ("Work", "Short", "Height"):
            if trial.returncode or trial.stdout == result:
                raise SystemExit(f"Expected a different {tag} comparison")
            (work / f"Changed{tag}.lean").write_bytes(trial.stdout)
        elif not trial.returncode or b"review fork choice" not in trial.stderr:
            raise SystemExit(f"Expected a rejected {tag} expression")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review fork choice source {name}")
    work.mkdir()
    exe = work / "project"
    subprocess.run(["go", "build", "-o", exe, HERE / "project.go"],
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"}, check=True)
    source, profile = node / "core/forkchoice.go", node / "params/ghost/profile.go"
    layout = work / "ChoiceLayout.lean"
    result = subprocess.check_output([exe, source, profile])
    if result != (HERE / layout.name).read_bytes():
        raise SystemExit("Review the projected proof-of-work fork choice")
    layout.write_bytes(result)
    controls(work, exe, source, profile, result)

    rows = work / "ChoiceRows.lean"
    overlay = work / "overlay.json"
    dst = node / "core/fork_selection_test.go"
    if dst.exists():
        raise SystemExit("Fork choice fixture conflicts with existing node source")
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    test = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", overlay,
        "-run", "^TestChoiceProjection$", "./core"
    ], cwd=node, env={**os.environ, "GHOST_CHOICE_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(test.stdout, end="", flush=True)
    test.check_returncode()
    if test.stdout.count("--- PASS: TestChoiceProjection (") != 1:
        raise SystemExit("Expected exactly one compiled choice observation test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Review the compiled fork decisions")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
