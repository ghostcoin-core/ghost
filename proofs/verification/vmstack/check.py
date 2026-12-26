"""Check the projected Ghost VM profile, stack effects and observed executions."""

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
    "VMValues VMRules VMTable VMEffects VMData VMValidation VMRows VMGate VMPush "
    "VMScan VMBytes VMPacked VMBranch VMRun VMWindow VMObserved VMTrials VMChecks"
).split()
GENERATED = {"VMRules", "VMTable", "VMObserved"}
REQUIRED = {"Ghost.VMStack." + name for name in (
    "combinedDemand combinedResult shapedCons exactDepth completeTrace minimumExact "
    "indexBound accessLength execution safePrefix popTop replaceTop dupExact swapExact swapTwice "
    "stackLimit fullRange counts allRows verified selected everyByte byteOutside pushRange dupRange swapRange "
    "frozenFirst underflow interval overflow addressLast canPeek passes depthBound tableExact dispatchExactly "
    "tableMinimum exactMaximum admitted instruction "
    "fetch outsideStop byteFetched dropMin clamp immediateData pushWidth truncated appendZeroes pushValue "
    "byteBound fitsWord pushExec maskValues masksExact supported groupWidth continuous span skipRange progresses "
    "allocation signedRoom nothingBehind forward pastImmediate scanExact boundaryExact appendBoundary separated "
    "destination noPayload jumpBack jumpTaken notTaken handlerWidth takenOnly stepKind aligned "
    "initial beyond entry continued reachable eachStep dispatchPrefix leavesFrame "
    "segment pieces piece beyondChunk spanBytes byteBounded maskPosition chunkBit chunkClear chunks "
    "fillExact filled packedRead packedJump packedBranch "
    "lowerAccess lowerTrace window untouched wordAt setWord appendWord accessWords traceWords inputWord stepWords pcEntry pcCopies "
    "trialCounts boundaries allRearrangements allImmediates storedBytes actualJumps coverage"
).split()}

FIXTURE = """open Ghost.VMStack
def fixed : Row := ⟨0,⟨0,0⟩,.halt,[],[],false,false,false⟩
"""


def compile_module(work, name):
    source = work / f"{name}.lean"
    original = HERE / source.name
    if name not in GENERATED:
        shutil.copyfile(original, source)
    require(source.read_bytes() == original.read_bytes(), f"Changed VM module {name}")
    log = bridge["run"]([*bridge["LEAN"], "-o", f"{name}.olean", source.name],
                        work, LEAN_PATH=str(work))
    return bridge["check_axioms"](log, name)


def examples(root, test, setup, claims, search, accept=False):
    (root / test).write_text(setup + "".join(f"example : {c} := by decide\n" for c in claims))
    result = subprocess.run([*bridge["LEAN"], test], cwd=root, text=True,
                            env={**os.environ, "LEAN_PATH": search}, check=False,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = result.stdout
    if accept:
        require(result.returncode == 0 and not log.strip(), f"Expected baseline to pass.\n{log}")
        return
    first = len(setup.splitlines()) + 1
    failures = re.findall(r"^" + re.escape(test) + r":(\d+):\d+: error: Tactic `decide` proved that the proposition",
                          log, re.MULTILINE)
    require(result.returncode == 1 and sorted(map(int, failures)) == list(range(first, first + len(claims)))
            and log.count("error:") == log.count("is false") == len(claims),
            f"Expected specific false propositions in {root.name}/{test}.\n{log}")


def changed_sources(work):
    # The modified table checks use only generic validators. Do not import
    # any module containing a result already proved for the original table.
    rules = "import VMRules\n"
    table = "import VMTable\nimport VMValidation\n"
    cases = {
        "low": ("VMRules", "depth < r.declared.take", "depth <= r.declared.take",
                "nodeGate fixed {} 0 = .execute"),
        "high": ("VMRules", "depth > maximum r", "depth >= maximum r",
                 "nodeGate fixed {} 1024 = .execute"),
        "mask": ("VMRules", "[0,1,3,7,15", "[0,1,3,6,15", "bitGroup 3 0 = 7"),
        "pop": ("VMTable", "0x50,⟨1,0⟩,.next,[.pop]", "0x50,⟨1,0⟩,.next,[.peek]",
                "table[0x50]?.map check = some true"),
        "dup": ("VMTable", ".dup 16,[.dup 16]", ".dup 15,[.dup 15]",
                "table[0x8f]?.map check = some true"),
        "swap": ("VMTable", ".swap 16,[.swap 17]", ".swap 15,[.swap 16]",
                 "table[0x9f]?.map check = some true"),
        "gas": ("VMTable", "0x37,⟨3,0⟩,.next,[.pop,.pop,.pop],[0,2]",
                "0x37,⟨3,0⟩,.next,[.pop,.pop,.pop],[0,2,3]", "table[0x37]?.map check = some true"),
        "memory": ("VMTable", "0x53,⟨2,0⟩,.next,[.pop,.pop],[0]",
                   "0x53,⟨2,0⟩,.next,[.pop,.pop],[2]", "table[0x53]?.map check = some true"),
    }
    examples(work, "Baseline.lean", table + FIXTURE, [c[-1] for c in cases.values()], str(work), True)
    for name, (module, old, new, claim) in cases.items():
        root = work / name
        search = os.pathsep.join((str(root), str(work)))
        source = f"{module}.lean"
        baseline = (HERE / source).read_text()
        actual = (root / source).read_text()
        require(baseline.count(old) == 1 and actual == baseline.replace(old, new), f"Check {name} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", f"{module}.olean", source], root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {name}")
        setup = (rules if module == "VMRules" else table) + FIXTURE
        examples(root, "Mutation.lean", setup, [claim], search)
    print(f"Rejected {len(cases)} modified stack and bitmap projections.")


def negatives(work):
    setup = "import VMChecks\n" + FIXTURE + "def row (k : Nat) := table[k]?.getD fixed\n"
    claims = (
        "limit = 1023",
        "(row 1).declared = ⟨1,1⟩",
        "maximum (row 1) = 1024",
        "nodeGate (row 1) {} 1 = .execute",
        "nodeGate (row 1) {} 2 = .under 2 2",
        "nodeGate (row 0x5f) {} 1024 = .execute",
        "nodeGate (row 0x80) {} 1023 = .over 1023 1023",
        "nodeGate (row 0x31) {frozen:=true} 0 = .under 0 1",
        "nodeGate (row 0x3b) {frozen:=true,allowed:=false} 0 = .forbidden 59",
        "nodeGate (row 0x3b) {frozen:=true,allowed:=false} 1 = .execute",
        "nodeGate (row 0x3b) {frozen:=true,constructing:=true} 0 = .under 0 1",
        "checked 1 [.pop,.peek] = some 0",
        "checked 1024 [.push] = some 1025",
        "nodeAccess [1,2,3] 0 (.dup 2) = [1,2,3,3]",
        "nodeAccess [1,2,3] 0 (.swap 3) = [1,3,2]",
        "pushData [97,12] 0 2 = [0,12]",
        "numeric (pushData [97,12] 0 2) = 12",
        "width 128 = 33",
        "getOp [86] 1 = 86",
        "validDest [96,91] (isInstruction [96,91]) 1 = true",
        "branch [91] (isInstruction [91]) 0 0 true = none",
        "branch [91] (isInstruction [91]) 0 0 false = some 0",
        "(resume [1] {} {} 0).isSome = true",
        "(resume [253] {} ⟨0,[1,2]⟩ 0).isSome = true",
        "storeChunk (fun _ => 1) 3 3 0 = 56",
        "slotMask 16 0 2 = none",
        "slotMask 7 5 1 = some 0",
        "packed [96,91,98,91] 1 = true",
        "packed [96,91,98,91] 2 = false",
        "bitmaps.all testBitmap = false",
        "execute [1,2,3,4] 7 (row 1).accesses = [7,2,3]",
        "execute [1,2,3,4] 7 (row 0x91).accesses = [4,2,3,1]",
        "word (row 0x58) [88] ⟨0,[]⟩ 7 = 7",
        "jumps.all testJump = false",
        "pushed.length = 33",
    )
    examples(work, "WrongVM.lean", setup, claims, str(work))
    print(f"Rejected {len(claims)} false VM claims.")


def main(work):
    names = set()
    for module in MODULES:
        names.update(compile_module(work, module))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost VM stack and dispatch results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
