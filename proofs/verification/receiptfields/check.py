"""Check receipt reconstruction, the compiled observations and false claims."""

import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
MODULES = (
    "ReceiptValues ReceiptLayout ReceiptCodec ReceiptRoute ReceiptWalk ReceiptReaders "
    "ReceiptLookup ReceiptGas ReceiptFeed ReceiptTrial ReceiptCodes ReceiptObserved ReceiptCases"
).split()
GENERATED = {"ReceiptLayout", "ReceiptCodes", "ReceiptObserved"}
REQUIRED = {"Ghost.ReceiptFields." + name for name in (
    "statusIff statusBack tagBack statusNormalizes storageOrder storageBack freshBack "
    "payloadOrder payloadUnique canonicalBack receiptKinds indexKinds ghostKinds typedIff typedErrors "
    "priced nativeFree absentHeader creation stampValues stampAt stampOrder stampContext "
    "positions walkAppend receipts txPositions receiptAt eventAt flattened serials consecutive "
    "deriveIff inOrder unpackOk unpackIff persisted fullIff absent readBack rawAgrees collected "
    "unmatched firstHit firstOnly lookupIff lookupStored lookupLog gasExact gasSum canonicalStatuses restored "
    "receiptReplay segmentLogs streamPayloads segmentOrder replayedLogs publishedLogs "
    "compiledReads compiledKinds compiledStatus compiledMixed compiledExecution"
).split()}


def compile_module(work, name, source=HERE):
    path = work / f"{name}.lean"
    original = source / path.name
    if name not in GENERATED:
        shutil.copyfile(original, path)
    require(path.is_file() and path.read_bytes() == original.read_bytes(),
            f"Missing or changed module {name}")
    output = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", path.name],
                           work, LEAN_PATH=str(work))
    return bridge["check_axioms"](output, name)


def dependencies(work):
    # The integrated run already checked these imports in the same fresh
    # build. A standalone run instead compiles them all from source here.
    for directory, names in (
        ("txgate", "TxGateLayout TypeGate"),
        ("processor", "ProcessorSpec ProcessorLayout ProcessorStep ProcessorRun ProcessorPairing ProcessorOutcome"),
        ("validation", "ValidationTypes ValidationLayout First Body Trees Validation"),
        ("iteration", "IterationSpec IterationLayout IterationStep IterationCache"),
        ("importer", "ImportSpec ImportLayout ImportGate"),
        ("blockgas", "BlockGasSpec BlockGasLayout BlockGasStep BlockGasTrace"),
        ("publication", "PublicationTypes ReorgEvents PublicationLayout Publication PublicationEffects"),
    ):
        previous = work.parent / ("publication" if directory == "publication" else "blockgas")
        source = HERE.parent / directory
        for name in names.split():
            if not previous.is_dir():
                compile_module(work, name, source)
                continue
            if directory in {"blockgas", "publication"}:
                require((previous / f"{name}.lean").read_bytes() == (source / f"{name}.lean").read_bytes(),
                        f"Review the {name} dependency")
            shutil.copyfile(previous / f"{name}.olean", work / f"{name}.olean")


def drift(work):
    changed = work / "modified"
    extracted = (changed / "ReceiptLayout.lean").read_text()
    expected = (HERE / "ReceiptLayout.lean").read_text().replace("j + 1", "j - 1")
    require(extracted == expected, "Expected a change only in the log counter")
    for name in ("TxGateLayout", "TypeGate"):
        shutil.copyfile(work / f"{name}.olean", changed / f"{name}.olean")
    compile_module(changed, "ReceiptValues")
    compile_module(changed, "ReceiptLayout", changed)
    compile_module(changed, "ReceiptCodec")
    shutil.copyfile(HERE / "ReceiptRoute.lean", changed / "ReceiptRoute.lean")
    result = subprocess.run([*bridge["LEAN"], "ReceiptRoute.lean"], cwd=changed, text=True,
                            env={**os.environ, "LEAN_PATH": str(changed)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == 1 and "omega could not prove" in result.stdout
            and "List.range' (j - 1)" in result.stdout and "List.range' (j + 1)" in result.stdout,
            "Expected the position proofs to reject the changed Go counter.\n" + result.stdout)
    print("The log position proofs rejected a change to the Go log counter.")


def negatives(work):
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    for name, claim in (
        ("Failure", "nodeStatus [0] = some ⟨0,[]⟩"),
        ("Short", "nodeTyped 1 82 none = .unsupported"),
        ("Direct", "nodeTyped 2 88 (some [1]) = .unsupported"),
        ("Unknown", "nodeTyped 2 89 (some [1]) = .accepted"),
        ("Shape", "parse (nodeCanonical wire 9) = some wire"),
        ("Cumulative", "nodeGas 1 90 97 = 97"),
        ("Word", "nodeGas 1 97 90 = 0"),
        ("Root", "nodeCreation ⟨86,1,true,7,1,0,0⟩ = some (7,1)"),
        ("Price", "nodePrice acct (nodeBase none) = 20"),
        ("Body", "(readFull ctx none (some [])).isSome = true"),
        ("Raw", "readLogs (some [⟨[2],300,[ev]⟩]) = none"),
        ("Count", "derive ctx [acct] [] = some []"),
        ("Log", "(stamp ctx acct 2 1 [ev,ev]).map Event.index = [0,1]"),
        ("Removed", "((collect ctx [acct] (some [wire]) true).map Event.removed) = [false]"),
        ("Order", "stream Event.height true [saved 7,saved 6] = [7,6]"),
        ("Discard", "((segment (fun e => if e.removed then 1 else 0) true (saved 6)).logs) = [0]"),
        ("Lookup", "lookup false true true 1 (some [entry]) ≠ none"),
        ("Duplicate", "first 1 0 [entry,entry] = some (1,entry)"),
    ):
        test = f"Wrong{name}.lean"
        (bad / test).write_text(
            "import ReceiptCases\nopen Ghost.ReceiptFields\n"
            "def ctx : Context := ⟨5,3,some 10⟩\n"
            "def acct : Tx := ⟨82,1,false,7,1,20,2⟩\n"
            "def ev : Payload := ⟨2,[3],[4]⟩\n"
            "def wire : Stored := ⟨[1],300,[ev]⟩\n"
            "def entry := line ctx initial (acct,⟨⟨1,[]⟩,300,[ev]⟩)\n"
            "def saved (n : Nat) : BlockRows := ⟨n,⟨5,n,some 10⟩,[(acct,⟨⟨1,[]⟩,300,[ev]⟩)]⟩\n"
            f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, claim)


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected receipt modules")
    dependencies(work)
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(REQUIRED == seen, f"Changed receipt results {sorted(REQUIRED ^ seen)}")
    drift(work)
    negatives(work)
    print(f"Checked {len(seen)} receipt field results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
