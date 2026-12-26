"""Check the kernel results, counterexamples and projections of changed Go guards."""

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
    "AncestorSpec AncestorLayout AncestorWalk AncestorReplay AncestorBatch AncestorSend "
    "AncestorSide AncestorBridge AncestorFixtures AncestorRows AncestorCases"
).split()
ROUTING = "RoutingSpec RoutingLayout RoutingGates RoutingQueue RoutingDispatch RoutingKnown".split()
REQUIRED = {"Ghost.Ancestors." + name for name in (
    "stateFirst restoreFirst stepThrough stopDuringWalk walkPrefix nearest ranOut restoreFailure "
    "foundIff readPrefix stopBeforeCall failedCall previousOnFailure finalUsesTip replayOrder "
    "anchoredReplay noReplayAtTip missingState recoveryFailure heavyIff lightIff appendSize "
    "sizeExact memoryLimitInclusive splitPreservesOrder quietEmpty quietBound quietAppend "
    "validHeavy validTail validSegments everySegment tailIsFinal sendNext sendPrefix heavyFailure "
    "stopAfterHeavy fullEnd partialEnd sendTrace submittedKeys onlyPrefix completeOrder "
    "noHeaderAnchor failedHeaderRestore anchoredBatches canonicalReuse conflictingRoot beyondHead "
    "readParentTd carryTd storedNoWrite writeInterrupted recentCons afterCons visitStep scanPrefix "
    "atFirstOther visitFailure totalDifficulty forkError noReorg reorgAtPrevious sideFailure "
    "sideDecision routedSide routedRecovery afterKnownPrefix routedReplay observedRecovery observedSide"
).split()}


def reuse_routing(routing, dest):
    for name in ROUTING:
        src = routing / f"{name}.lean"
        obj = routing / f"{name}.olean"
        require(src.is_file() and obj.is_file() and
                src.read_bytes() == (HERE.parent / "routing" / src.name).read_bytes(),
                f"Recheck sibling routing before ancestors, dependency {name} missing or changed")
        shutil.copyfile(obj, dest / obj.name)


def invoke(work, *args, expected=0):
    result = subprocess.run([*bridge["LEAN"], *args], cwd=work,
                            env={**os.environ, "LEAN_PATH": str(work)}, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == expected, f"Unexpected result for {args}.\n" + result.stdout)
    return result.stdout


def compile_module(work, name, quiet=False):
    source = f"{name}.lean"
    if name not in ("AncestorLayout", "AncestorRows"):
        shutil.copyfile(HERE / source, work / source)
    log = invoke(work, "-o", f"{name}.olean", source)
    if not quiet:
        print(log, end="", flush=True)
    return bridge["check_axioms"](log, name)


def false_claims(work):
    preamble = (
        "import AncestorCases\nopen Ghost.Ancestors Ghost.Routing\n"
        "def block : Block := ⟨⟨5, 5⟩, 4, 10, 7⟩\n"
        "def parent : Block := ⟨⟨4, 4⟩, 3, 11, 1⟩\n"
        "def cold : Link := { block := block }\n"
        "def hot : Link := { block := parent, available := true }\n"
        "def restored : Link := { cold with recoverable := true }\n"
        "def c : Cursor := ⟨2, some 13, parent.key, parent.key⟩\n"
        "def candidate : Candidate := {link := cold, err := none, difficulty := 3}\n"
        "def ok : RunBatch := fun _ _ => ⟨⟨17, none⟩, false⟩\n"
        "def fail : RunBatch := fun _ _ => ⟨⟨17, some interrupted⟩, true⟩\n"
        "def stop : RunBatch := fun _ _ => ⟨⟨17, none⟩, true⟩\n"
        "def full : Batch := ⟨[{block with bytes := 67108865}], true⟩\n"
        "def tailBatch : Batch := ⟨[parent], false⟩\n"
    )
    claims = (
        ("skipping the closest anchor", "(locate .headers [restored, hot]).out = .found parent.key [cold]"),
        ("continuing past a failed restore",
         "(locate .blocks [{restored with restoreError := some interrupted}, hot]).out = .found parent.key [cold]"),
        ("ignoring lookup interruption",
         "(recover {cold with stopAfterLookup := true} [hot]).out.err = none"),
        ("replaying the anchor", "submitted (recover cold [hot]).actions = [parent.key, block.key]"),
        ("reversing detached replay",
         "submitted (replay block [hot, cold]).actions = [block.key, parent.key]"),
        ("promoting a detached import", "(replay block [cold]).actions = [.submit [block.key] false true]"),
        ("returning the failed block hash",
         "(recover {cold with importError := some interrupted} [hot]).out.hash = block.key.hash"),
        ("recovering through a missing parent", "(recover cold []).out.err = none"),
        ("losing the missing-parent index", "(rebuild ok 3 []).out.index = 0"),
        ("retaining the index after failed recovery",
         "(rebuild ok 3 [{restored with restoreError := some interrupted}]).out.index = 3"),
        ("splitting too early", "heavy 2047 67108864 = true"),
        ("splitting too late", "heavy 2048 1 = false"),
        ("missing a size crossing", "heavy 2 67108865 = false"),
        ("dropping a final partial batch", "splitBatches [] 0 [parent] = []"),
        ("discarding the tail return index", "(send ok 0 [tailBatch]).out.index = 0"),
        ("keeping an intermediate return index", "(send fail 0 [full]).out.index = 17"),
        ("letting stop mask a failure", "(send fail 0 [full]).out.err = none"),
        ("sending past a stop",
         "submitted (send stop 0 [full, tailBatch]).actions = [block.key, parent.key]"),
        ("treating matching hashes as different",
         "classify 5 {candidate with canonical := some ⟨5, 10, none⟩} = .reject"),
        ("ignoring the canonical root check",
         "classify 5 {candidate with canonical := some ⟨6, 10, none⟩} = .extend"),
        ("overwriting a stored block", "(extend c {candidate with known := true}).actions = [.write block.key 16]"),
        ("dropping accumulated difficulty", "(extend c candidate).actions = [.write block.key 3]"),
        ("consuming an unrelated block", "(scan 5 c [candidate]).out = .ready {c with index := 3}"),
        ("advancing fork choice on canonical reuse",
         "(after 5 c [{candidate with canonical := some ⟨5, 10, some 25⟩}]).last = block.key"),
    )
    file = work / "Refuse.lean"
    file.write_text(preamble + "".join(f"example : {stmt} := by decide\n" for _, stmt in claims))
    log = invoke(work, file.name, expected=1)
    lines = re.findall(r"^Refuse\.lean:(\d+):\d+: error: Tactic .decide. proved that the proposition$",
                       log, re.M)
    require(log.count(": error:") == log.count("\nis false\n") == len(claims),
            "Expected false proposition diagnostics only.\n" + log)
    for line, (reason, _) in enumerate(claims, preamble.count("\n") + 1):
        require(str(line) in lines, f"Expected rejection of {reason}.\n" + log)
    print(f"The kernel rejected {len(claims)} false ancestor claims.")


def changed_sources(work, routing):
    controls = (
        ("count", "count ≥ 2048", "count > 2048", "AncestorBatch",
         "⊢ 2048 < n ∨ 67108864 < size ↔ 2048 ≤ n ∨ 67108864 < size"),
        ("bytes", "memory > 64 * 1024", "memory ≥ 64 * 1024", "AncestorBatch",
         "⊢ 2048 ≤ n ∨ 67108864 ≤ size ↔ 2048 ≤ n ∨ 67108864 < size"),
        ("head", ".submit [item.key] false false", ".submit [item.key] false true",
         "AncestorReplay", "⊢ False"),
        ("height", "head ≥ b.link.block.key.height", "head > b.link.block.key.height",
         "AncestorSide", "⊢ (match if b.link.block.key.height < head then Path.reuse"),
    )
    layout = "AncestorLayout.lean"
    original = (work / layout).read_text()
    for key, before, after, target, goal in controls:
        changed = work / key
        require(original.count(before) == 1 and
                (changed / layout).read_text() == original.replace(before, after),
                f"Expected the changed {key} guard in the ancestor projection")
        reuse_routing(routing, changed)
        for name in MODULES[:MODULES.index(target)]:
            compile_module(changed, name, quiet=True)
        src = f"{target}.lean"
        shutil.copyfile(HERE / src, changed / src)
        log = invoke(changed, src, expected=1)
        require("error: unsolved goals" in log and goal in log,
                f"Expected {target} to reject the {key} control.\n" + log)
        print(f"{target} rejected the changed {key} projection.")


def main(work):
    routing = work.parent / "routing"
    for name in ("AncestorLayout.lean", "AncestorRows.lean"):
        path = work / name
        require(path.is_file() and path.read_bytes() == (HERE / name).read_bytes(),
                f"Run project.py and review {name} before checking ancestor recovery")
    reuse_routing(routing, work)
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(seen ^ REQUIRED)}")
    false_claims(work)
    changed_sources(work, routing)
    print(f"Checked {len(seen)} ancestor and side-chain results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
