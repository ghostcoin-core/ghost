"""Check receipt import proofs, counterexamples and source controls."""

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
    "ReceiptImportSpec ReceiptImportLayout ReceiptImportInput ReceiptImportHead ReceiptImportCold "
    "ReceiptImportAncient ReceiptImportBatch ReceiptImportLive ReceiptImportOutcome "
    "ReceiptImportComplete ReceiptImportFixtures ReceiptImportRows ReceiptImportCases"
).split()
REQUIRED = {"Ghost.ReceiptImport." + name for name in (
    "callShape pairedAt fetchedExactly downloaderCall badLinkFirst sidecarFirst checkedStep "
    "noSidecars later increasing ancientIff liveIff allPairs splitOrdered cutover closed rewound "
    "stayed advanced publishIff updateEffects snapshotOnly released freezerColumns remainingPairs "
    "frozenPairs initialTD runningTD laterTD keepGenesis dropContents keepHash otherHeader "
    "retainedNumbers deletedNumbers truncateBound retainedThrough attemptIndex genesisIff "
    "failedGenesis afterGenesis missingAncient appendFailure syncFailure refusedHead acceptedHead "
    "cleanupAfterHead ancientSuccessIff ancientIndex threshold resetAt firstCrossing failedBatch "
    "flushed finalPartial noEmptyWrite finalFailure writeOrder skippedReport failedReport stageReport "
    "updateBodies doneReport carryOrigin halted finished skippedOne nowActive stoppedBatch extended "
    "allLive stoppedFirst missingLive noMoreSkips liveFacts prefixes completeLive liveHead localIndex "
    "earlyValidation interruption otherError ancientStops liveFollows bothDone resultOrigin "
    "nonzeroIndex extraGroups extraCall indexBound ancientTrace headArchive liveArchive liveTrace "
    "joinedTrace completeImport observedCount observedResults observedState observedGroups "
    "observedCalls"
).split()}


def invoke(work, *args, expected=0):
    result = subprocess.run([*bridge["LEAN"], *args], cwd=work,
                            env={**os.environ, "LEAN_PATH": str(work)}, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == expected, f"Unexpected result for {args}.\n" + result.stdout)
    return result.stdout


def compile_module(work, name, quiet=False):
    source = f"{name}.lean"
    if name not in ("ReceiptImportLayout", "ReceiptImportRows"):
        shutil.copyfile(HERE / source, work / source)
    log = invoke(work, "-o", f"{name}.olean", source)
    if not quiet:
        print(log, end="", flush=True)
    return bridge["check_axioms"](log, name)


EXAMPLES = """open Ghost.ReceiptImport
def sampleA : Pair := ({key := ⟨1,7⟩, parent := 5, difficulty := 3}, [11,12])
def sampleB : Pair := ({key := ⟨2,8⟩, parent := 7, difficulty := 5}, [21,22])
def sampleC : Pair := ({key := ⟨3,9⟩, parent := 8, difficulty := 7}, [31,32])
def alter (p : Pair) (a : Access) : Pair := ({p.1 with access := a}, p.2)
def missing := alter sampleB {header := false, known := true}
def cached := alter sampleA {known := true}
def active := alter sampleA {bytes := 102400}
def paused := alter sampleB {stopped := true, header := false}
def blob : Pair := ({sampleA.1 with transactions := [⟨0,false⟩,⟨3,true⟩]}, [])
def pick : Choice := {headerHeight := 1, snap := ⟨0,5⟩}
def bridgeVote : Choice := {pick with headerHeight := 3}
def coldStore : Ancient := {
  genesis := {key := ⟨0,5⟩, parent := 0, difficulty := 4},
  firstTD := 7, previousSnap := 0, choice := pick}
def refused : Ancient := {coldStore with choice := {pick with lock := false}}
def warmStore : Live := {choice := bridgeVote}
def trial : Calls := ⟨1, coldStore, warmStore⟩
def coldRun (a : Ancient) := writeAncient a [sampleA]
def successful := run trial [sampleA, sampleB, sampleC]
def miss := run trial [sampleA, sampleB, alter sampleC {header := false}]
def closedVote := writeLive {choice := {pick with lock := false}} [sampleA]
def badWrite := alter sampleA {bytes := 102400, flushError := some (.other 1)}
def broken := run {trial with ancient := {coldStore with cleanupError := some (.other 1)}} [sampleA, sampleB]
"""


def false_claims(work):
    claims = [
        "(call trial [] []).isSome",
        "(call trial [sampleA.1, sampleB.1] [sampleA.2]).isSome",
        "validate none 0 [sampleA, sampleC] = none",
        "validate none 0 [blob, sampleA] = some (.discontinuity 1)",
        "validate none 0 [sampleA, blob] = some (.sidecar sampleA.1.key 1)",
        "unexpected ⟨2,true⟩",
        "successor (2^64-1) = 2^64",
        "ancientPart 1 [sampleA] = []",
        "livePart 1 [sampleA, sampleB] = [sampleA]",
        "published successful.actions = [sampleC.1.key]",
        "committed successful.actions = [sampleA, sampleB, sampleC]",
        "(updateHead {pick with failed := true} sampleA.1.key).published",
        "(updateHead pick sampleB.1.key).published",
        ".unlock ∈ (updateHead {pick with lock := false} sampleA.1.key).actions",
        ".sync ∈ (coldRun {coldStore with appendError := some (.other 1)}).actions",
        "(coldRun {coldStore with syncError := some (.other 1)}).error = none",
        ".truncate 0 none ∈ (coldRun refused).actions",
        "(coldRun {refused with truncateError := some (.other 1)}).error = some (.other 1)",
        "(writeAncient coldStore [alter sampleA {header := false}]).actions = []",
        "published broken.actions = []",
        "committed broken.actions = [sampleB]",
        "truncated 3 7 = 7",
        ".number 7 ∈ cleanup [sampleA] [sampleA.1.key]",
        ".body sampleB.1.key ∈ cleanup [sampleA] [sampleB.1.key]",
        "(rows sampleA [sampleB] 7).map Frozen.td = [10,15]",
        "full ⟨[],102399⟩",
        "committed (writeLive warmStore [badWrite]).actions = [badWrite]",
        ".reset ∈ (writeLive warmStore [sampleA]).actions",
        "ignored (writeLive warmStore [sampleB, cached]).actions = [cached]",
        "committed (writeLive warmStore [cached, sampleB]).actions = [cached,sampleB]",
        "(writeLive warmStore [cached,missing]).error = none",
        "miss.index = 2",
        "(writeLive warmStore [paused]).error = some (.missing sampleB.1.key)",
        "committed (writeLive warmStore [active, paused]).actions = []",
        "closedVote.error = some .side",
        "published closedVote.actions = [sampleA.1.key]",
        "(handle (fail .wrapped) (ok [])).error = none",
        "(handle (fail .interrupted) (fail .side)).error = some .side",
        "(handle (fail .interrupted) (ok [.sync])).actions = [.sync]",
    ]
    src = "import ReceiptImportLayout\n" + EXAMPLES
    cases = "".join(f"example : {claim} := by decide\n" for claim in claims)
    (work / "Refuse.lean").write_text(src + cases)
    log = invoke(work, "Refuse.lean", expected=1)
    first = src.count("\n") + 1
    lines = re.findall(r"^Refuse\.lean:(\d+):\d+: error: Tactic .decide. proved that the proposition$",
                       log, re.M)
    require(list(map(int, lines)) == list(range(first, first + len(claims)))
            and log.count(": error:") == log.count("\nis false\n") == len(claims),
            "Expected false propositions only.\n" + log)
    print(f"Rejected {len(claims)} false receipt import claims.")


def changed_sources(work):
    # Prove concrete witnesses against the selected Go projection. For each
    # changed projection reject both the original theorem and its witness.
    changes = (
        ("cut", "p.1.key.number ≤ limit", "p.1.key.number < limit",
         "Input", "ancientIff", "ancientPart 1 [sampleA] = [sampleA]"),
        ("blob", "tx.kind == 3", "tx.kind == 4",
         "Input", "checkedStep", "unexpected ⟨3,true⟩ = true"),
        ("height", "c.headerHeight ≥ tip.number", "c.headerHeight > tip.number",
         "Head", "advanced", "(updateHead pick sampleA.1.key).published = true"),
        ("rollback", ".truncate (successor c.previousSnap)", ".truncate (c.previousSnap)",
         "Ancient", "refusedHead", ".truncate 1 none ∈ (coldRun refused).actions"),
        ("columns", ".hash, .header, .body", ".hash, .body, .header",
         "Cold", "freezerColumns", "columns[1]? = some .header"),
        ("cleanup", ".receipts k, .header k", ".header k, .receipts k",
         "Cold", "dropContents", "(removeBlock sampleA)[1]? = some (.receipts sampleA.1.key)"),
        ("index", "fail (.missing p.1.key) i", "fail (.missing p.1.key) (i+1)",
         "Live", "allLive", "miss.index = 1"),
        ("threshold", "batch.bytes ≥ limitBytes", "batch.bytes > limitBytes",
         "Batch", "threshold", "full ⟨[],102400⟩ = true"),
        ("limit", "limitBytes : Nat := 102400", "limitBytes : Nat := 103424",
         "Batch", "threshold", "full ⟨[],102400⟩ = true"),
        ("final", "batch.bytes > 0 then flush", "batch.bytes ≥ 0 then flush",
         "Batch", "noEmptyWrite", ".write [] 0 ∉ (writeLive warmStore [cached]).actions"),
    )
    tests = [f"example : {case[-1]} := by decide\n" for case in changes]
    (work / "Witness.lean").write_text("import ReceiptImportLayout\n" + EXAMPLES + "".join(tests))
    invoke(work, "Witness.lean")
    original = (work / "ReceiptImportLayout.lean").read_text()
    extra = {"Ancient": ("Head", "Cold"), "Batch": ("Head",), "Live": ("Head", "Batch")}
    for (label, before, after, suffix, theorem, _), test in zip(changes, tests):
        changed = work / label
        require(original.count(before) == 1 and
                (changed / "ReceiptImportLayout.lean").read_text() == original.replace(before, after),
                f"Wrong {label} control projection")
        shutil.copyfile(work / "ReceiptImportSpec.olean", changed / "ReceiptImportSpec.olean")
        for name in ("Layout", *extra.get(suffix, ())):
            compile_module(changed, "ReceiptImport" + name, quiet=True)
        target = "ReceiptImport" + suffix
        src = f"{target}.lean"
        body = (HERE / src).read_text()
        start = body.index(f"theorem {theorem} ")
        end = body.index("\n\n", start)
        lo, hi = body[:start].count("\n") + 1, body[:end].count("\n") + 1
        code = body + "\n" + EXAMPLES
        (changed / src).write_text(code + test)
        log = invoke(changed, src, expected=1)
        errors = re.findall(rf"^{target}\.lean:(\d+):\d+: error: ", log, re.M)
        witness = f"{src}:{code.count(chr(10))+1}:"
        require(any(lo <= int(line) <= hi for line in errors)
                and re.search(rf"^{re.escape(witness)}\d+: error: Tactic .decide. proved", log, re.M)
                and "\nis false\n" in log, f"Expected rejection of {label} in {theorem} and its witness.\n{log}")
        print(f"Changed {label} projection failed {theorem} and its witness.")


def main(work):
    for file in ("ReceiptImportLayout.lean", "ReceiptImportRows.lean"):
        path = work / file
        require(path.is_file() and path.read_bytes() == (HERE / file).read_bytes(),
                f"Run the receipt import projector and review {file}")
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(seen == REQUIRED, f"Changed receipt import results {sorted(seen ^ REQUIRED)}")
    false_claims(work)
    changed_sources(work)
    print(f"Checked {len(seen)} receipt import results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
