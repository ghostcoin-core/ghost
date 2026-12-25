"""Build the import routing proofs and verify statement and Go source controls."""

import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = (
    "RoutingSpec RoutingLayout RoutingGates RoutingQueue RoutingDispatch RoutingKnown "
    "RoutingFixtures RoutingRows RoutingCases"
).split()
REQUIRED = {"Ghost.Routing." + name for name in (
    "previousFirst fallbackHeader skipIff skipRequiresKnown cleanNeverSkipped "
    "knownWithoutSnapshots knownCurrentLayer missingLayer gapRequiresProcessing "
    "zeroRequiresProcessing unresolvedParent clockWindow admittedIff rejectedFirst "
    "zeroDifficulty limitInclusive eligibleIff leadingAfterTrim firstLate firstUnrelated "
    "queuePrefix attemptsOrdered additionsOrdered queuedThroughEnd lateAfterPrefix "
    "stopAfterPrefix postFuture postOther deferIff prunedSide prunedRecovery futureQueue "
    "unknownWithParent unrelatedError knownReexecution cleanHandoff queueReturns normalIff "
    "enterIff reenterIff forkFailure forkBreak writeFailure ignoredPrefix writtenPrefix "
    "knownToDispatch allIgnored futureAfterIgnored queueNoWrites dispatchNoWrites "
    "stableNoWrites observedSkips observedClocks observedRoutes"
).split()}


def invoke(work, *args, expected=0):
    result = subprocess.run([*bridge["LEAN"], *args], cwd=work,
                            env={**os.environ, "LEAN_PATH": str(work)}, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == expected, f"Unexpected result for {args}.\n" + result.stdout)
    return result.stdout


def compile_module(work, name, quiet=False):
    src = f"{name}.lean"
    if name not in ("RoutingLayout", "RoutingRows"):
        shutil.copyfile(HERE / src, work / src)
    log = invoke(work, "-o", f"{name}.olean", src)
    if not quiet:
        print(log, end="", flush=True)
    return bridge["check_axioms"](log, name)


def false_claims(work):
    preamble = (
        "import RoutingCases\nopen Ghost.Routing\n"
        "def known : Row := { err := some (.supplied 1 {known := true}) }\n"
        "def future : Row := { err := some (.supplied 2 {future := true}) }\n"
        "def unknown : Row := { err := some (.supplied 3 {unknown := true}) }\n"
        "def both : Row := { err := some (.supplied 4 {pruned := true, future := true}) }\n"
    )
    claims = (
        ("skipping a clean result", "skip none {} = true"),
        ("skipping an unrelated error", "skip future.err {} = true"),
        ("forcing reprocessing with current snapshot", "skip known.err ⟨true, true, none, none⟩ = false"),
        ("skipping a snapshot gap", "skip known.err ⟨true, false, some .present, none⟩ = true"),
        ("overriding a zero previous root", "skip known.err ⟨true, false, some .zero, some .absent⟩ = true"),
        ("ignoring a missing parent header", "skip known.err ⟨true, false, none, none⟩ = true"),
        ("reprocessing despite two missing layers", "skip known.err ⟨true, false, none, some .absent⟩ = false"),
        ("refusing the inclusive deadline", "admission ⟨100, 130, false⟩ = .ignore"),
        ("enqueuing zero difficulty", "admission ⟨100, 130, true⟩ = .enqueue"),
        ("ignoring a late zero-difficulty block", "admission ⟨100, 131, true⟩ = .ignore"),
        ("deferring an orphan with no prior queue", "deferred {} unknown.err = true"),
        ("enqueuing a future block after a trim", "additions (start {} [known, future]).events = [1]"),
        ("enqueuing unrelated descendants", "additions (start {} [future, {}, unknown]).events = [0, 2]"),
        ("reversing queued blocks", "additions (start {} [future, unknown]).events = [1, 0]"),
        ("tail starting on an unknown parent", "additions (postLoop 1 [unknown]).events = [1]"),
        ("omitting the first post-loop future block", "additions (postLoop 1 [future]).events = []"),
        ("giving future priority over pruned", "additions (start {} [both]).events = [0]"),
        ("resetting the recovery index", "(dispatch {setHead := false} 2 [both]).exit = .returned ⟨0, none⟩"),
        ("discarding the side-chain index", "(dispatch {} 2 [both]).exit = .returned ⟨2, none⟩"),
        ("preserving a known error after reorg",
         "(start {} [{known with reorg := true, above := true}]).exit = .normal ⟨0, known.err⟩"),
        ("continuing after a fork error",
         "(start {} [{known with forkErr := future.err}, known]).exit = .normal ⟨2, none⟩"),
        ("marking a failed known write",
         "(rewriteKnown {} 0 [{known with writeErr := future.err}]).events = [.write 0, .mark 0]"),
    )
    test = work / "Refuse.lean"
    test.write_text(preamble + "".join(f"example : {stmt} := by decide\n" for _, stmt in claims))
    log = invoke(work, test.name, expected=1)
    lines = re.findall(r"^Refuse\.lean:(\d+):\d+: error: Tactic .decide. proved that the proposition$",
                       log, re.M)
    require(log.count(": error:") == log.count("\nis false\n") == len(claims),
            "Expected false proposition diagnostics only.\n" + log)
    for line, (reason, _) in enumerate(claims, preamble.count("\n") + 1):
        require(str(line) in lines, f"Expected rejection of {reason}.\n" + log)
    print(f"The kernel rejected {len(claims)} false routing claims.")


def changed_sources(work):
    controls = (
        ("deadline", "t.stamp > deadline t", "t.stamp ≥ deadline t",
         "RoutingGates", "⊢ t.stamp < deadline t"),
        ("leading", "i == 0 || (flags err).unknown", "i == 0 && (flags err).unknown",
         "RoutingQueue", "⊢ i = 0 ∧ (flags err).unknown = true ↔ i = 0 ∨"),
        ("pruned", "if (flags err).pruned then", "if (flags err).future then",
         "RoutingDispatch", "⊢ (flags (current rows)).future = false →"),
    )
    layout = "RoutingLayout.lean"
    original = (work / layout).read_text()
    for key, old, new, target, goal in controls:
        bad = work / key
        require(original.count(old) == 1 and (bad / layout).read_text() == original.replace(old, new),
                f"Review the {key} control in the source projection")
        for name in MODULES[:MODULES.index(target)]:
            compile_module(bad, name, quiet=True)
        src = f"{target}.lean"
        shutil.copyfile(HERE / src, bad / src)
        log = invoke(bad, src, expected=1)
        require("error: unsolved goals" in log and goal in log,
                f"Expected {target} to fail on the {key} control.\n" + log)
        print(f"{target} rejected the changed {key} guard.")


def main(work):
    for name in ("RoutingLayout.lean", "RoutingRows.lean"):
        path = work / name
        require(path.exists() and path.read_bytes() == (HERE / name).read_bytes(),
                f"Run project.py and review {name} before checking routing")
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(seen ^ REQUIRED)}")
    false_claims(work)
    changed_sources(work)
    print(f"Checked {len(seen)} block import routing results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
