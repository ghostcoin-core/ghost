"""Check the archive proofs with the upstream importer and compiled observations."""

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
IMPORTS = (
    "ReceiptImportSpec ReceiptImportLayout ReceiptImportInput ReceiptImportSplit ReceiptImportHead ReceiptImportCold "
    "ReceiptImportAncient ReceiptImportBatch ReceiptImportLive ReceiptImportOutcome ReceiptImportComplete"
).split()
MODULES = (
    "EraTypes EraLayout EraPacking EraSchedule EraCounts EraRows EraContiguous EraStored EraFiles "
    "EraReplay EraComplete EraStops EraExport EraMeasured EraCompare EraTrace "
    "EraLink EraReadCost EraDecoded EraIndexed EraExample"
).split()
CODEC = (
    "CodecLayout CodecInterval CodecAccess CodecReset CodecSections CodecCursor CodecHistory CodecValues CodecRange CodecWork"
).split()
GENERATED = {"EraLayout", "EraMeasured"}
REQUIRED = {"Ghost.EraArchive." + name for name in (
    "observedBoundaries observedCount observedHead observedFreezer observedRecords "
    "observedSyncStop acceptedStride exactLimit terminalOffset lastStep scheduleDone dataExact "
    "restore exactSyncCount seededOnce emittedNonempty fromFile validatePrefix validateSuffix "
    "interval contiguous batchValid fileValid fullWidth entireArchive noLive cutAll lightBuffer "
    "countStep tailCount packCount batchCount fileCount boundedHead snapAhead admitted chunkAt "
    "noWrap offsetWidth permittedNext chunksBounded allHeights inclusiveRange uniqueHeight "
    "coveredHeight eachFile withTail acrossFiles entireSequence ascending allPositive emptyReady "
    "drainForm drainCount drainExact pendingProper drainReady prepareReady safeSum beforeOverflow "
    "bufferedSize bufferedProper callDone noSeed exactPiece aboveOne singleSeed syncTotal "
    "genesisGate laterGate rowCounts reportedTotal rowShape rowsFit checkedRows afterDrain "
    "putReady putExact packReady packExact batchesProper batchesExact fileBoundaries filesProper "
    "filesExact oneOnly allPayloads completedIff throughPrefix stopAtHeader stopAtReceipt "
    "staleHead failedSync failedWrite successfulCalls onlyAncient storedActions reportedSuccess "
    "receiptAck storedPairs once observedChunks observedReimport observedUnique byteCountFits "
    "decodedRow oneEquivalent readerEquivalent outputSize oneCount acceptedFileCount "
    "sectionsRead allStreams fileCost sequenceCost sourceCoverage sequenceLength "
    "decodedReplay noExtraReads readsFailTogether decodedIndex indexList "
    "indexedLength indexedHeights lastIndex allIndexed indexedReplay indexedAt finalRow "
    "exampleReadable exampleFinalRead exampleFinalIndex exampleRead exampleRows exampleWrites exampleReplay"
).split()}


def invoke(work, *args, expected=0, base=None):
    paths = [work] if base is None else [work, base]
    run = subprocess.run([*bridge["LEAN"], *args], cwd=work, text=True,
                         env={**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))},
                         capture_output=True, check=False)
    require(run.returncode == expected, f"Unexpected result for {args}.\n{run.stdout}{run.stderr}")
    return run.stdout


def reject(work):
    before = """import EraExample
open Ghost.EraArchive Ghost.ReceiptImport

def first : Entry := sampleEntry 1
def second : Entry := ⟨(⟨⟨2, 2⟩, 1, 2, [], {}, true⟩, []), 1⟩
def genesisBlock : Block := ⟨⟨0, 0⟩, 0, 0, [], {}, true⟩
def vote : Choice := { headerHeight := 2, snap := genesisBlock.key }
def normal : Calls := ⟨0, { genesis := genesisBlock, firstTD := 1, previousSnap := 0, choice := vote }, ⟨vote, none⟩⟩
def broken : Calls := {normal with ancient.syncError := some (.other 1)}
def good : Attempt := ⟨[first], normal, [true], 1⟩
def bad : Attempt := ⟨[first], broken, [true], 0⟩
"""
    claims = [
        "storageBytes true [toySource] = 852180",
        "storageBytes false [toySource] = 426090",
        "archive (logs [toyAttempt]) = []",
        "syncs (logs [toyAttempt]) = 2",
        "published (stored toyAttempt.call toyAttempt.chunk).actions = [(toyBlock 1).key]",
        "(opened (steps true toySource)).length = 3",
        "(decodeFiles toyDecoder toyChecks true [{toySource with calls := [toyCall, toyCall]}]).isSome = true",
        "(decodeFiles toyDecoder toyChecks true [toySource]).isSome = false",
        "cutoff = 65",
        "splitAtLimit cutoff (payload [first,second]) = 1",
        "(drain {}).emitted.length = 1",
        "batches [first,second] = [[second,first]]",
        "files [[first], [second]] = [[first,second]]",
        "(batches [sampleEntry 8388609,first]).length = 1",
        "(batches [first,sampleEntry 8388608]).length = 1",
        "(observe [8388608]).2.2.2.1 = 8388608",
        "stored normal [first] = stored normal []",
        "finished good = false",
        "finished bad = true",
        "finished {good with snap := 0} = true",
        "headersReady {good with headers := [false]} = true",
        "(attempted [bad,good]).length = 2",
        "(attempted [{good with headers := [false]},good]).length = 1",
        "published (stored broken [first]).actions ≠ []",
        "archive (stored normal [first]).actions = [first.pair]",
        "actualFileHead = 0",
        "actualReplayed = 257",
        "actualFrozen = 66",
        "actualStopSnap = actualStopHead",
        "actualStopSyncs = 3",
        "lastHeight 0 257 999 = 0",
        "reexport 10 12 2 = [[10,11]]",
        "reexport 10 12 2 = [[10,11],[11,12]]",
        "(reexport maxHeight maxHeight 1).flatten = [0]",
        "finish 1 129 128",
        "(indexedFile toyChecks endFile).rows.map Row.index = [0]",
        "(indexedFile toyChecks endFile).rows.length = 0",
        "(source endFile).calls.length = 1",
        "(source endFile).start + (source endFile).count < Ghost.EraCodec.modulus",
    ]
    (work / "Refuse.lean").write_text(before + "".join(f"example : {p} := by decide\n" for p in claims))
    log = invoke(work, "Refuse.lean", expected=1)
    start = before.count("\n") + 1
    lines = re.findall(r"^Refuse\.lean:(\d+):\d+: error: Tactic .decide. proved that the proposition$",
                       log, re.M)
    require(list(map(int, lines)) == list(range(start, start + len(claims)))
            and log.count(": error:") == log.count("\nis false\n") == len(claims),
            "Expected only false propositions.\n" + log)
    print(f"Rejected {len(claims)} false archive claims.")


def variants(work):
    changes = {
        "blocks": "observedCount", "budget": "observedBoundaries", "file": "acceptedStride",
        "cutoff": "observedFreezer", "early": "observedBoundaries", "full": "exactLimit",
        "exact": "observedBoundaries", "stride": "terminalOffset", "inclusive": "terminalOffset",
        "last": "lastStep", "snap": "observedHead",
    }
    src = (HERE / "EraCompare.lean").read_text()
    for name, theorem in changes.items():
        bad = work / name
        generated = bad / "EraLayout.lean"
        require(generated.read_bytes() != (HERE / "EraLayout.lean").read_bytes(), f"Unchanged case {name}")
        invoke(bad, "-o", "EraLayout.olean", "EraLayout.lean", base=work)
        (bad / "EraCompare.lean").write_text(src)
        log = invoke(bad, "EraCompare.lean", expected=1, base=work)
        pos = src.index(f"theorem {theorem} ")
        stop = src.index("\n\n", pos)
        first, last = src[:pos].count("\n") + 1, src[:stop].count("\n") + 1
        errors = re.findall(r"^EraCompare\.lean:(\d+):\d+: error: Tactic .decide. proved", log, re.M)
        require(any(first <= int(i) <= last for i in errors) and "\nis false\n" in log,
                f"Missing counterexample for {name} in {theorem}.\n{log}")
        print(f"Changed {name} failed {theorem}.")


def main(work):
    require(work != HERE, "Use an isolated archive work directory")
    require({f.stem for f in HERE.glob("*.lean")} == set(MODULES), "Review archive module set")
    for package, modules in (("receiptimport", IMPORTS), ("eracodec", CODEC)):
        built = work.parent / package
        for name in modules:
            src = name + ".lean"
            require((built / src).read_bytes() == (HERE.parent / package / src).read_bytes(),
                    f"Review the imported {name} source")
            shutil.copyfile(built / (name + ".olean"), work / (name + ".olean"))
    seen = set()
    for name in MODULES:
        src = name + ".lean"
        if name not in GENERATED:
            shutil.copyfile(HERE / src, work / src)
        require((work / src).read_bytes() == (HERE / src).read_bytes(), f"Changed projection {name}")
        log = invoke(work, "-o", name + ".olean", src)
        print(log, end="", flush=True)
        seen.update(bridge["check_axioms"](log, name))
    require(seen == REQUIRED, f"Changed archive results {sorted(seen ^ REQUIRED)}")
    reject(work)
    variants(work)
    print(f"Checked {len(seen)} archive results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
