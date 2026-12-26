"""Check the memory proof, altered projections and interpreter observations."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
stack = runpy.run_path(str(HERE.parent / "vmstack/check.py"))
bridge = stack["bridge"]
require = bridge["require"]
examples = stack["examples"]
PREREQUISITES = (
    "VMValues VMRules VMTable VMEffects VMData VMValidation VMRows VMGate VMPush "
    "VMScan VMBytes VMPacked VMBranch VMRun"
).split()
MODULES = (
    "MemTypes MemRules MemTable MemMath MemRanges MemCost MemRows MemDynamic MemForward "
    "MemCharge MemProof MemLimits MemShort MemGrowth MemSequence MemObserved MemChecks MemProgram"
).split()
GENERATED = {"MemTable", "MemRules", "MemObserved"}
REQUIRED = {"Ghost.VMMemory." + name for name in (
    "params capFit zeroFit lowSmall lowBound subSmall addExact mulExact addSome mulSome paid wordExact "
    "leastWords aligned alignedExact capExact roundingExact roundFits boundaries lengthLe regionLe sizeLe "
    "exactRange noLength lastByte both overlap measured sized sizedSmall readBound newReady totalAtCap "
    "wordBound totalMonotone totalStrict totalBound rawExact commitReady noShrink cached difference unchanged "
    "chargePositive feeBound costExact distinct entries selected member linked access smallCall smallPerWord "
    "perWordFee eventFee initFee dynamicExact forwardLe limited childExact paidChild nonzeroResize settlePaid "
    "settleShort ceiling once quoteAligned finish staticFailure shapeFailure coldFailure ceilingFailure quoted "
    "unfunded funded calculated correct debit growthFunded stepReady extraBound fitsBudget minimum firstQuadratic "
    "reserve offered temporaryBound temporaryFits callbackShort dynamicShort badInit "
    "resizedData preserves dataStep fitted instruction increment telescopes emptyFrame samePeak profile "
    "observations gasCases compiledCharges fromFrame sequenceCost fullBudget exactBudget oneShort traceSteps splitCost"
).split()}

FIXTURE = """open Ghost.VMMemory
def pick (code : Nat) : Op := (ops.find? fun op => op.code == code).getD ⟨0,0,.fixed 0 0,.plain⟩
def zero : Args := fun _ => 0
"""


def prerequisites(work):
    root = work.parent / "vmstack"
    for name in PREREQUISITES:
        source = root / f"{name}.lean"
        require(source.read_bytes() == (HERE.parent / "vmstack" / source.name).read_bytes(),
                f"Changed vmstack prerequisite {name}")
        shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")


def compile_module(work, name):
    source = work / f"{name}.lean"
    original = HERE / source.name
    if name not in GENERATED:
        shutil.copyfile(original, source)
    require(source.read_bytes() == original.read_bytes(), f"Changed memory module {name}")
    log = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", source.name],
                        work, LEAN_PATH=str(work))
    return bridge["check_axioms"](log, name)


def changed_sources(work):
    # Only import the changed definitions and plain data, with no
    # pre-existing theorem about the original constants or opcodes.
    setup = "import MemRules\nimport MemTable\n" + FIXTURE
    cases = {
        "linear": ("MemRules", "linear : Nat := 3", "linear : Nat := 4",
                   "memoryGas {} 32 = some ⟨3,3⟩"),
        "square": ("MemRules", "divisor : Nat := 512", "divisor : Nat := 1024",
                   "memoryGas {} 736 = some ⟨70,70⟩"),
        "init": ("MemRules", "maxInit : Nat := 49152", "maxInit : Nat := 49150",
                 "dynamicBase (fun _ => 49152) {} 0 (.init 2 2) = some 3072"),
        "cold": ("MemRules", "2600 - 100", "2601 - 100", "upfront {warm:=false} (.invoke false false) = 2500"),
        "value": ("MemRules", "transferCost : Nat := 9000", "transferCost : Nat := 9001",
                  "callExtras (fun _ => 1) {} true false = 9000"),
        "cap": ("MemRules", "cap : Nat := 137438953440", "cap : Nat := 137438953408",
                "memoryGas {} 137438953440 = some ⟨36028809887088637,36028809887088637⟩"),
        "store": ("MemTable", ".fixed 0 1,.plain", ".fixed 0 2,.plain", "measure zero (pick 83).shape = some 1"),
        "output": ("MemTable", ".pair 5 6 3 4", ".pair 6 5 3 4",
                   "measure (fun i => if i = 5 then 99 else 0) (pick 241).shape = some 0"),
        "events": ("MemTable", ".events 1 4", ".events 1 3",
                   "dynamicBase zero {} 0 (pick 164).tariff = some 1875"),
    }
    examples(work, "Baseline.lean", setup, [c[-1] for c in cases.values()], str(work), True)
    for name, (module, old, new, claim) in cases.items():
        root = work / name
        search = os.pathsep.join((str(root), str(work)))
        source = f"{module}.lean"
        baseline = (HERE / source).read_text()
        actual = (root / source).read_text()
        require(baseline.count(old) == (2 if name == "output" else 1)
                and actual == baseline.replace(old, new), f"Check {name} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", f"{module}.olean", source], root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {name}")
        examples(root, "Mutation.lean", setup, [claim], search)
    print(f"Rejected {len(cases)} changed memory projections.")


def negatives(work):
    setup = "import MemProgram\n" + FIXTURE + """def invoke := args [2^255,0,0,0,32,32,32]
def cold : Context := {warm:=false,empty:=true}
def bill (gas : Nat) := charge (pick 241) invoke cold {} gas
"""
    claims = (
        "end64 (2^255) 0 = none",
        "end64 0 modulus = some 0",
        "end64 (modulus-1) 1 = some 0",
        "end64 (modulus-2) 1 = none",
        "wordCount 33 = 1",
        "wordCount (modulus-1) = 0",
        "safeMul (wordCount (modulus-31)) 32 = some 0",
        "rounded (args [modulus-33]) (pick 83).shape = none",
        "measure (args [3,67,39]) (pick 94).shape = some 42",
        "measure (args [0,0,0,32,2,63,8]) (pick 241).shape = some 34",
        "memoryGas {} (cap+1) = some ⟨0,0⟩",
        "memoryGas ⟨704,66⟩ 705 = some ⟨3,69⟩",
        "memoryGas ⟨736,70⟩ 32 = some ⟨3,3⟩",
        "memoryGas ⟨32,3⟩ 64 = some ⟨6,6⟩",
        "resizeData [1,2,3] 2 = [1,2]",
        "resizeData [2] 3 = [2,2,2]",
        "useGas 3 3 = none",
        "safeAdd (modulus-1) 1 = some 0",
        "charge (pick 81) (args [modulus]) {} {} 2 = reject .overflow 2 {}",
        "(charge (pick 81) (args [modulus]) {} {} 3).status = .outOfGas",
        "(charge (pick 83) (args [cap,0]) {} {} 1000).status = .overflow",
        "(charge (pick 83) zero {} {} 5).mem = ⟨32,3⟩",
        "(charge (pick 83) zero {} {} 5).mem.cache = 0",
        "(charge (pick 83) zero {} {} 6).status = .outOfGas",
        "dynamicBase (args [0,0,49153]) {} 0 (pick 240).tariff = some 3074",
        "dynamicBase (args [0,0,33]) {} 0 (pick 245).tariff = some 4",
        "dynamicBase (args [0,0,0,33]) cold 0 (pick 60).tariff = some 6",
        "dynamicBase (args [0,1]) {} 0 (pick 164).tariff = some 1875",
        "callExtras (args [0,0,1]) cold true true = 9000",
        "callGas 67 3 (2^255) = 64",
        "(bill 2605).status = .enter",
        "(bill 2605).mem = ⟨64,6⟩",
        "(bill 2605).gas = 5",
        "(bill 2605).child = 0",
        "(bill 2606).status = .outOfGas",
        "(bill 2670).child = 64",
        "(bill 2670).gas = 0",
        "spent {} trace = 73",
        "result 105 = some (0,returned)",
        "result sequenceGas = none",
        "move [1,2,3] 1 0 2 = [1,1,1]",
    )
    examples(work, "WrongMemory.lean", setup, claims, str(work))
    print(f"Rejected {len(claims)} false memory claims.")


def main(work):
    prerequisites(work)
    names = set()
    for module in MODULES:
        names.update(compile_module(work, module))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost memory and gas results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
