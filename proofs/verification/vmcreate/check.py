"""Check the creation, initialization, settlement and journal proofs."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
flow = runpy.run_path(str(HERE.parent / "vmflow/check.py"))
bridge, examples = flow["bridge"], flow["examples"]
require, compile_module = bridge["require"], flow["compile_module"]
PREREQUISITES = flow["MODULES"][:flow["MODULES"].index("FlowTrials") + 1]
MODULES = (
    "CreateTable CreateRules CreateHost CreateCost CreateDispatch CreateFrame "
    "CreateJournal CreateTrials CreateLimit CreateObserved CreateChecks"
).split()
GENERATED = {"CreateTable", "CreateObserved"}
REQUIRED = {"Ghost.VMCreate." + name for name in (
    "constants codeGate oversized badPrefix unpaid codeDebit initRun initComplete initEffects "
    "insufficient exhaustedNonce collision hostRun successEntered response rows selection ordinary "
    "tariff gasGate prepare gasReturn progress next ordinaryStep rejected created dispatchExact "
    "extend single halted advanced execute settle started installed attempted restored journal "
    "failedConstructor retained conserved canonical database constructor counts outcomes bothMethods "
    "plainInitialization plainExits saltedInitialization saltedExits compiled correspondence replay "
    "zeroCode zeroRegion pushesExact limitRun compiledLimits codeBoundary conservedBalances"
).split()}


def prerequisites(work):
    flow["prerequisites"](work)
    root = work.parent / "vmflow"
    reuse = all((root / f"{name}.olean").is_file() and (root / f"{name}.lean").is_file()
                for name in PREREQUISITES)
    print(f"{'Reusing' if reuse else 'Rebuilding'} {len(PREREQUISITES)} frame prerequisites.")
    for name in PREREQUISITES:
        source = flow["HERE"] / f"{name}.lean"
        dest = work / source.name
        if name != "FlowTable":
            shutil.copyfile(source, dest)
        require(dest.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
        if reuse:
            require((root / source.name).read_bytes() == source.read_bytes(),
                    f"Different checked frame module {name}")
            shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
        else:
            compile_module(work, name)


def changed_sources(work):
    setup = "import CreateTable\nopen Ghost.VMCreate\n"
    cases = {
        "deposit": ("deposit : Nat := 200", "deposit : Nat := 201", "deposit = 200"),
        "maximum": ("maximumCode : Nat := 24576", "maximumCode : Nat := 24575", "maximumCode = 24576"),
        "reserve": ("reserveDivisor : Nat := 64", "reserveDivisor : Nat := 65", "reserveDivisor = 64"),
        "prefix": ("bannedPrefix : UInt8 := 0xef", "bannedPrefix : UInt8 := 0xee", "bannedPrefix = 239"),
    }
    examples(work, "Baseline.lean", setup, [c[-1] for c in cases.values()], str(work), True)
    for label, (old, new, claim) in cases.items():
        root = work / label
        search = os.pathsep.join((str(root), str(work)))
        source = "CreateTable.lean"
        baseline = (HERE / source).read_text()
        require(baseline.count(old) == 1 and (root / source).read_text() == baseline.replace(old, new),
                f"Check {label} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", "CreateTable.olean", source], root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {label}")
        examples(root, "Mutation.lean", setup, [claim], search)
    print(f"Rejected {len(cases)} changed creation tables.")


def negatives(work):
    setup = """import CreateChecks
open Ghost.VMCreate
def owner : Context := ⟨12,3,19,none⟩
def funded := {owner with initial:=some ⟨5,0,[]⟩}
def occupied := {owner with initial:=some ⟨5,1,[]⟩}
def plain : Request := ⟨.plain,8,2000,[],none⟩
def under (fuel : Nat) : Ghost.VMFlow.Machine := {gas:=fuel,vm:={stack:=[33,0,7]}}
def sent := request .plain (under 40000)
def salted := request .salted {gas:=40000,vm:={stack:=[11,33,0,7]}}
def blocked (gas : Nat) := charge .plain (under gas)
def attempt : Attempt := ⟨plain,⟨.reverted,11,[33],[]⟩⟩
def perform (r : Exit) : Reply := ⟨r,77,[11,12],[]⟩
def recorded (why : Ghost.VMFlow.Reason) (r : Exit) : Record :=
  ⟨⟨why,99,{},[]⟩,[],[],[⟨plain,perform r⟩]⟩
def result (why : Ghost.VMFlow.Reason) (r : Exit) := readback funded false (recorded why r)
"""
    claims = (
        "method 240 = some .salted",
        "method 245 = none",
        "Method.arity .salted = 3",
        "bill .plain (under 40000) = 32002",
        "bill .salted (under 40000) = 32010",
        "(blocked 32009).status = .enter",
        "(blocked 32010).status = .outOfGas",
        "(blocked 32010).mem.bytes = 33",
        "sent.gas = 7990",
        "sent.input.length = 64",
        "sent.value = 33",
        "sent.salt = some 0",
        "salted.salt = some 7",
        "salted.gas = sent.gas",
        "(settleCode 200 [1] []).reason = .unpaid",
        "(settleCode 199 [1] []).reason = .deployed",
        "(settleCode 199 [1] []).gas = 199",
        "(settleCode 1000 [239] []).reason = .deployed",
        "(settleCode 0 [239] []).reason = .unpaid",
        "(settleCode 1000 [0,239] []).reason = .prefix",
        "(settleCode 0 [] []).reason = .unpaid",
        "host owner plain = some ⟨.deployed,0,[],[]⟩",
        "host funded plain = some ⟨.collision,0,[],[]⟩",
        "host occupied plain = some ⟨.collision,2000,[],[]⟩",
        "host occupied {plain with value:=20} = some ⟨.collision,0,[],[]⟩",
        "host {owner with nonce:=2^64-1} plain = some ⟨.nonce,0,[],[]⟩",
        "host {owner with nonce:=2^64-2} plain = some ⟨.nonce,2000,[],[]⟩",
        "runInit {plain with input:=[254]} = some ⟨.exception,2000,[],[]⟩",
        "(perform .deployed).word owner = 0",
        "(perform .reverted).word owner = owner.address",
        "(perform .deployed).buffer = [11,12]",
        "(perform .reverted).buffer = []",
        "(perform .exception).buffer = [11,12]",
        "(changed owner false attempt).nonce = 3",
        "(result .returned .collision).warm = false",
        "(result .returned .funds).warm = true",
        "(result .returned .nonce).nonce = 4",
        "(result .returned .exception).target = none",
        "(result .returned .deployed).balance = 19",
        "(result .returned .deployed).target = some ⟨8,1,[11,12]⟩",
        "(result .returned .unpaid).target = some ⟨13,1,[11,12]⟩",
        "(result .reverted .deployed).nonce = 4",
        "(result .invalid .deployed).target = none",
        "(result .reverted .reverted).warm = true",
        "localCode {code:=[96,240,0]} = false",
        "localCode {code:=[240]} = true",
        "parentCode {code:=[245]} = false",
        "parentCode {code:=[85]} = true",
        "(limitResult 24576 4915200).reason = .unpaid",
        "(limitResult 24576 4915199).reason = .deployed",
        "(limitResult 24577 5000000).reason = .deployed",
        "(limitResult 24577 0).reason = .unpaid",
        "(limitResult 24575 4915200).left = 0",
        "(limitResult 24576 4915199).warm = false",
        "(limitResult 24577 5000000).existsAfter = true",
        "(limitResult 24575 5000000).nonce = 0",
        "(changed funded false attempt).target = none",
        "(charge .plain {gas:=60000,vm:={stack:=[49153,0,0]}}).status = .enter",
        "(charge .salted {gas:=60000,vm:={stack:=[0,1,2^64,0]}}).status = .outOfGas",
        "(charge .salted {gas:=60000,vm:={stack:=[0,0,2^64,0]}}).status = .overflow",
    )
    test = work / "WrongCreation.lean"
    test.write_text(setup + "".join(f"example : ¬ ({claim}) := by decide +kernel\n" for claim in claims))
    log = bridge["run"]([*bridge["LEAN"], test.name], work, LEAN_PATH=str(work))
    require(not log.strip(), "Unexpected negative control output")
    print(f"Refuted {len(claims)} false creation claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected creation modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name not in GENERATED:
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed creation module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost creation results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
