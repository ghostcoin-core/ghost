"""Check executable VM flow, journal replay and account settlement."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
calls = runpy.run_path(str(HERE.parent / "vmcalls/check.py"))
bridge, examples = calls["bridge"], calls["examples"]
require, compile_module = bridge["require"], calls["compile_module"]
PREREQUISITES = {
    "vmcalls": ("CallTypes CallRules StoreRules CallPaths CallGas CallTrace CallReturn CallStack "
                "CallJournal CallEffects CallStorage CallRefund").split(),
    "gasfees": "GasTerms GasRules Prepayment Settlement".split(),
    "txgate": "TxGateLayout Schemes".split(),
    "intrinsic": ("IntrinsicTypes IntrinsicRules IntrinsicCounts IntrinsicArithmetic IntrinsicAuth "
                  "IntrinsicBudget IntrinsicEntry").split(),
}
MODULES = (
    "FlowTypes FlowTable FlowRules FlowProfile FlowBytes FlowWorld FlowBranch FlowValid FlowStep "
    "FlowRun FlowMeter FlowReceipt FlowAccount FlowMirror FlowEdits FlowJournal FlowTrials "
    "FlowObserved FlowHostChecks FlowChecks"
).split()
GENERATED = {"FlowTable", "FlowObserved"}
REQUIRED = {"Ghost.VMFlow." + name for name in (
    "inventory excluded linked handler plainCost dynamicCost storageRows jumps stopTag supportExact "
    "paddedSize encodeSize bigEndian wordRoundTrip writeLength sliceResult expansion "
    "focusCons readCons writeSame writeOther replaceCell appendClean focused storeCost "
    "index resumed taken rejectedJump targetExact skipTarget jumpPayload "
    "beginFrame Valid.gasBound failed noGas stop implicitStop advanceWith flatStep loadStep "
    "storeStep memoryStep enter stepExact sound complete unique terminates location branchTags "
    "faultEvent executed noData total paidAdvance payment paidStore noChild paidMemory paidHandler "
    "paidStep charges telescope revertResult exceptionalResult successResult settle publicRun "
    "warmExact accountReady accountRun storeView mirrorStore mirrorWarm mirrorTransient "
    "counterEditOnly quoteOnly mirrorPrice mirrorAdvance mirrorPlain mirrorLoad mirrorWrite "
    "mirrorMemory mirrorHandler mirrorStep mirrorRun receiveMirror journalResult accountJournal "
    "fixtureFee canonical fixtures compiled realFrames scalarRows sourceRows readBits signedDiv "
    "signedMod zeroDivisors signedLimit modularExact fullWidth comparisons signExtended fullSign "
    "signedShift wideShift scalarWidth popOne peekOne replaceArgs argument fixedStep readOperand "
    "scalarStep sourceStep requestedRange previousWindow previousIndex previousParent windowEdges "
    "fillExact fillSize fillRead cachedExact cacheSeries entryFields frameReadback scalarObserved sourceObserved "
    "continuingCost logRow copyRow returnBounds emptyReturn copyBounds copySegments logCost payloadExact "
    "logIndex publishedPayloads logDiscarded returnBoundsResult resolveLogs logBase emissionFee "
    "logAdvance logMemory logPrice logStep logCharges receiptBudget mirrorLog readLogs logObserved copyObserved "
    "accountRow externalRow addressMask addressCosts codePadding codeSegments copyPrice emptyCodeAccount "
    "missingAccount selfQuery senderQuery queryStep inspectStep mirrorAddress copyInner probed mirrorInspect "
    "preparedExact accessReadback passiveEdit passiveRun passiveActions journalColumns enteredColumns frameColumns "
    "accountsObserved compiledAccounts compiledLogs compiledState compiledWords joinChecked "
    "byteLimit expTariff powerLoopExact exponentWord exponentRow digestRow digestPrice digestExact "
    "twoInputs exponentStep digestStep powerProgress traceOnly coveredQuery observedDigest "
    "compiledDynamic dynamicObserved ordinaryUnchanged interruptedJump noJumpAfter sameFlag "
    "Valid.sameCode activeSignal cutoffBound noLaterJump scheduledRun timedTotal interruptedEffects "
    "trialSchedule compiledCancellation cancelObserved realSchedules pollBytes nonPolling "
    "unchangedSuffix terminalBranch releaseRow releaseQuote releaseDebit releaseDispatch releaseExact "
    "zeroRelease releaseProgress policyDenial creditView debitView distribution balanceKept "
    "balanceMoved mirrorDelivery deliveredColumns routedAmount enteredAmount addressSettlement "
    "compiledReleases releaseObserved invokeRow routeSafe callReturn callBound childExact "
    "callReady callReply invokeDispatch invokeProgress advancedContacts handlerContacts "
    "contactStep contactTrace matchedContact contactView failedContact mirrorInvoke passiveInvoke "
    "verifiedChild trialContacts matchedTrial childCoverage allRoutes realChildren compiledCallerExits "
    "compiledContextCalls compiledPayments compiledReturnData compiledValueCalls"
).split()}


def prerequisites(work, checked=None):
    calls["prerequisites"](work, checked)
    # A trusted fresh sibling stage can supply matching checked objects.
    for package, modules in PREREQUISITES.items():
        root = work.parent / package
        if checked is not None and not root.is_dir():
            root = checked
        reuse = all((root / f"{name}.olean").is_file() and (root / f"{name}.lean").is_file()
                    for name in modules)
        print(f"{'Reusing' if reuse else 'Rebuilding'} {len(modules)} {package} prerequisites.")
        for name in modules:
            source = HERE.parent / package / f"{name}.lean"
            dest = work / source.name
            if name not in ("CallRules", "StoreRules", "GasRules", "IntrinsicRules"):
                shutil.copyfile(source, dest)
            require(dest.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
            if reuse:
                require((root / source.name).read_bytes() == source.read_bytes(),
                        f"Different checked {package} module {name}")
                shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
            else:
                compile_module(work, name)


def changed_sources(work):
    setup = "import FlowTable\nopen Ghost.VMFlow\n"
    cases = {
        "jump": (".plain .jump 8", ".plain .jump 9", "decode 86 = .plain .jump 8"),
        "branch": (".plain .jumpi 10", ".plain .jumpi 11", "decode 87 = .plain .jumpi 10"),
        "target": (".plain .stack 1,", ".plain .stack 2,", "decode 91 = .plain .stack 1"),
        "add": (".plain .add 3", ".plain .sub 3", "decode 1 = .plain .add 3"),
        "less": (".plain .lt 3", ".plain .gt 3", "decode 16 = .plain .lt 3"),
        "signed": ("(.scalar .sdiv) 5", "(.scalar .smod) 5", "decode 5 = .plain (.scalar .sdiv) 5"),
        "wide": ("(.scalar .addmod) 8", "(.scalar .mulmod) 8", "decode 8 = .plain (.scalar .addmod) 8"),
        "origin": ("(.source .origin) 2", "(.source .caller) 2", "decode 50 = .plain (.source .origin) 2"),
        "release": ("def releaseBase : Nat := 5000", "def releaseBase : Nat := 5001", "releaseBase = 5000"),
        "empty": ("def releaseCreate : Nat := 25000", "def releaseCreate : Nat := 24999", "releaseCreate = 25000"),
        "exp": ("def expByte : Nat := 50", "def expByte : Nat := 51", "expByte = 50"),
        "account": (".inspect .size", ".inspect .hash", "decode 59 = .inspect .size"),
        "window": ("(.source .blockHash) 20", "(.source .blockHash) 21",
                   "decode 64 = .plain (.source .blockHash) 20"),
    }
    examples(work, "Baseline.lean", setup, [c[-1] for c in cases.values()], str(work), True)
    for label, (old, new, claim) in cases.items():
        root = work / label
        search = os.pathsep.join((str(root), str(work)))
        source = "FlowTable.lean"
        baseline = (HERE / source).read_text()
        actual = (root / source).read_text()
        # The same GasMidStep constant determines JUMP, ADDMOD and MULMOD.
        expected = baseline.replace(old, new)
        if label == "jump":
            for op in ("addmod", "mulmod"):
                expected = expected.replace(f"(.scalar .{op}) 8", f"(.scalar .{op}) 9")
        require(baseline.count(old) == 1 and actual == expected,
                f"Check {label} projection")
        log = bridge["run"]([*bridge["LEAN"], "-o", "FlowTable.olean", source], root, LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {label}")
        examples(root, "Mutation.lean", setup, [claim], search)
    print(f"Rejected {len(cases)} changed execution projections.")


def negatives(work):
    setup = """import FlowChecks
open Ghost.VMFlow
def program (code : List UInt8) : Program := {code}
def result (bytes : List UInt8) (gas fuel : Nat) :=
  run (program bytes) fuel (start (program bytes) gas)
def interruption (code : List UInt8) (gas trigger : Nat) :=
  timedRun (program code) 32 trigger (start (program code) gas)
def cancelWhy (code : List UInt8) (gas trigger : Nat) :=
  (interruption code gas trigger).map (fun tr => tr.halt.why)
def cancelLeft (code : List UInt8) (gas trigger : Nat) :=
  (interruption code gas trigger).map (fun tr => (usage tr.halt).left)
def exitWhy (code : List UInt8) (gas : Nat) :=
  (result code gas 32).map (fun tr => tr.halt.why)
def path (code : List UInt8) (gas : Nat) :=
  (result code gas 32).map (fun tr => tr.events.map Event.pc)
def account : Program := {code:=[0], value:=7, initial:=[(1,9)]}
def offer : Ghost.GasFees.Offer := ⟨1000,20,4,7,7⟩
def outcome (why : Reason) : Halt := ⟨why,80,{counter:=300,slots:=[⟨1,⟨9,0⟩⟩]},[42]⟩
def pricedFrame := publicFrame account offer 11 22 19 817000 []
def history : Context := {number:=257, history:=[173,172,171]}
def withEvent (why : Reason) : Halt :=
  ⟨why,80,{logs:=[⟨[10,20],[12,13]⟩]},[]⟩
def events (why : Reason) := receiptLogs {code:=[0], context:={firstLog:=3}} (withEvent why)
def book : Program :=
  {code := [0], value := 3, context := {address:=12, sender:=13, balance:=7, emptyCode:=37},
   peers := [(11,{balance:=2,label:=37}), (13,{balance:=42,nonce:=1,label:=37}),
     (14,{nonce:=1,label:=37}), (15,{code:=[97,72,33],label:=77})]}
def callerBook := {book with children := [⟨.success,800,[11,12]⟩]}
def sameFrame (kind : Ghost.VMCalls.Kind) (dest value : Nat) : Machine :=
  let pre := [1,0,2,0] ++ (if Ghost.VMCalls.takesValue kind then [value] else [])
  {gas:=40000, vm:={stack:=pre ++ [dest,1000]}, response:=[33]}
def site (kind : Ghost.VMCalls.Kind) (dest value : Nat) :=
  callSite callerBook (sameFrame kind dest value) kind
def call := sameFrame .call 15 0
def atCall := site .call 15 0
def response (x : Ghost.VMCalls.Child) :=
  reply {book with children := [x]} call atCall
def request := contact callerBook call atCall
def releaseAt (b : Nat) (warm : List Nat := []) : Machine :=
  {gas:=40000, vm:={stack:=[b]}, world:={addresses:=warm}}
def emptyBook := {book with value:=0, context:={book.context with balance:=0}, policies:=[11]}
def releaseExit (b gas : Nat) :=
  let p := {book with code:=[255], policies:=[11]}
  (run p 2 {(releaseAt b) with gas}).map fun t => t.halt.why
def checkCopy (gas dst : Nat) : Machine := {gas, vm:={stack:=[1,0,dst,15]}}
def observedGas (why : Reason) := (receipt offer 17 (outcome why)).gas
def shown (why : Reason) := receipt offer 17 (outcome why)
def storage (why : Reason) := finalSlot account (outcome why) 1
def charged (code : List UInt8) (gas : Nat) :=
  (result code gas 32).map (fun tr => (usage tr.halt).left)
"""
    claims = (
        "supported (program [0xf1]) = false",
        "supported (program [0xf0]) = true",
        "exitWhy [0xf1] 3000 = some .stop",
        "callPrice callerBook call .call = 2800",
        "callPrice callerBook {call with world:={addresses:=[15]}} .call = 2803",
        "request.input = []",
        "request.child.data = [11]",
        "request.allowed = false",
        "({request with value:=1}).allowed = true",
        "({request with child:=⟨.exception,1,[]⟩}).allowed = true",
        "({request with child:=⟨.success,1001,[]⟩}).allowed = true",
        "(response ⟨.success,800,[11,12]⟩).gas = 37000",
        "(response ⟨.success,800,[11,12]⟩).memory.take 2 = [11,12]",
        "(response ⟨.revert,800,[11,12]⟩).flag = 1",
        "(response ⟨.revert,800,[11,12]⟩).memory.take 2 = [0,0]",
        "(response ⟨.exception,0,[]⟩).gas = 37197",
        "sourceAt book (resumedFrame callerBook call atCall) 0 .returnSize = 1",
        "route book (site .call 16 0) = .noCode",
        "route book (site .call 11 0) = .missing",
        "route book (site .call 15 11) = .missing",
        "route {book with policies:=[15]} (site .call 15 1) = .refused .funds",
        "Ghost.VMCalls.grant (site .callCode 15 1) = 1000",
        "(contact book call (site .delegate 15 0)).value = 0",
        "(contact book call (site .static 15 0)).value = 3",
        "isolated (program [96,85,0]) = false",
        "isolated (program [95,95,85,0]) = true",
        "supported (program [96,0xf1]) = false",
        "supported (program [0xfe]) = false",
        "exitWhy [0] 0 = none",
        "exitWhy [95] 1 = some .stop",
        "exitWhy [95] 2 = some .noGas",
        "exitWhy [87] 0 = some .noGas",
        "exitWhy [254] 3 = some .stop",
        "exitWhy [96,4,86,96,91] 20 = some .stop",
        "exitWhy [95,96,99,87,0] 15 = some .badJump",
        "exitWhy [96,1,96,99,87,0] 16 = some .stop",
        "exitWhy [91,95,86] 30 = some .badJump",
        "exitWhy [95,81] 5 = some .stop",
        "exitWhy [95,95,85] 2304 = some .stop",
        "exitWhy [95,95,253] 4 = some .returned",
        "path [96] 3 = some [0,1]",
        "path [127,1,2] 3 = some [0,3]",
        "path [96,4,86,0,91,0] 12 = some [0,2,3,4,5]",
        "(result [91,95,86] 30 2).isSome = true",
        "charged [96,4,86,96,91] 20 = some 9",
        "charged [95,95,253] 12 = some 0",
        "charged [95,84,95,84,0] 3000 = some 0",
        "charged [95,81,0] 20 = some 15",
        "padded [1,2,3] 1 4 = [2,3]",
        "encode 2 258 = [2,1]",
        "prewarmed 22 [⟨23,[1]⟩] = [1]",
        "initialCost {code:=[0],data:=[0,1]} [] 62744 = 83776",
        "(usage (outcome .reverted)).counter = 300",
        "(usage (outcome .invalid)).left = 80",
        "(usage (outcome .returned)).counter = 0",
        "transfer account (outcome .reverted) = 7",
        "storage .stop = 9",
        "storage .reverted = 0",
        "storage .badJump = 0",
        "observedGas .returned = 620",
        "observedGas .reverted = 736",
        "observedGas .invalid = 920",
        "(shown .reverted).status = true",
        "(shown .reverted).output = []",
        "(shown .invalid).output = [42]",
        "(shown .stop).cumulative = 736",
        "signed (scalarWord .sdiv (modulus-7) 3 0) = -3",
        "signed (scalarWord .smod (modulus-7) 3 0) = 2",
        "scalarWord .smod 7 0 1 = 7",
        "scalarWord .sdiv (2^255) (modulus-1) 0 = 0",
        "scalarWord .addmod (modulus-1) 1 3 = 0",
        "scalarWord .mulmod (2^255) 2 3 = 0",
        "scalarWord .mulmod 2 3 0 = 6",
        "scalarWord .signExtend 0 128 0 = 128",
        "scalarWord .signExtend 0 65407 0 = 65407",
        "scalarWord .slt (modulus-1) 0 0 = 0",
        "scalarWord .sgt 0 (modulus-1) 0 = 0",
        "signed (scalarWord .sar 1 (modulus-7) 0) = -3",
        "scalarWord .sar 256 (modulus-7) 0 = 0",
        "sourceWord pricedFrame 0 .origin = 22",
        "sourceWord pricedFrame 0 .address = 11",
        "sourceWord pricedFrame 0 .gasPrice = 4",
        "sourceWord pricedFrame 0 .selfBalance = 19",
        "sourceWord pricedFrame 0 .gasLimit = 1000",
        "requested 257 0 = true",
        "requested 257 1 = false",
        "requested 257 257 = true",
        "previous history 255 = 173",
        "previous history (2^64 + 256) = 173",
        "(series 257 [256,254,255] ⟨[],[173,172,171]⟩).1 = [173,172,171]",
        "charged [48,50,51,0] 10 = some 6",
        "charged [95,64,0] 100 = some 80",
        "exitWhy [95,95,160,0] 378 = some .stop",
        "exitWhy [95,95,160,0] 379 = some .noGas",
        "charged [96,1,95,160,0] 500 = some 112",
        "(events .reverted).length = 1",
        "(events .returnBounds).length = 1",
        "((events .stop).map Log.index) = [0]",
        "((events .returned).map Log.payload) = [⟨[20,10],[12,13]⟩]",
        "logGas (withEvent .stop).world.logs = 1125",
        "observedGas .returnBounds = 920",
        "returnFits 0 1 0 = true",
        "returnFits 5 2 3 = false",
        "returnFits 5 (2^64) 0 = true",
        "returnFits 5 (2^64-1) 1 = true",
        "copyReturn [9,8,7] [1,2,3,4] 1 1 2 = some [1,9,8,4]",
        "copyReturn [9,8,7] [1,2,3,4] 1 2 2 = some [1,7,0,4]",
        "exitWhy [95,95,95,62,0] 9 = some .returnBounds",
        "exitWhy [96,1,95,96,33,62,0] 16 = some .returnBounds",
        "lowAddress (2^160+11) = 2^160+11",
        "queryValue book 10 .hash = 37",
        "queryValue book 11 .hash = 0",
        "queryValue book 12 .balance = 7",
        "queryValue book 13 .balance = 42",
        "queryValue book 14 .hash = 0",
        "queryValue book 15 .size = 2",
        "queryValue book 15 .hash = 37",
        "addressPrice (mark {} 13) 13 = 2600",
        "addressPrice (mark {} 13) 15 = 100",
        "addressPrice {addresses:=[13]} 13 = 0",
        "copyProbe (checkCopy 99 0) = true",
        "copyProbe (checkCopy 100 0) = false",
        "copyProbe (checkCopy 3000 (2^64)) = true",
        "tariff book (checkCopy 3000 0) (.sized .extCopy) = 2603",
        "writeMem book .extCopy (Ghost.VMMemory.back [3,1,0,15]) [8,8,8] = [72,33,8]",
        "exitWhy [97,16,49,49,0] 2602 = some .stop",
        "charged [97,16,49,49,97,16,49,59,0] 3000 = some 2940",
        "passive (.edit (.balance 13 3)) = true",
        "powerWord 0 0 = 0",
        "powerWord 7 3 = 2187",
        "powerWord 2 256 = 1",
        "byteLength 0 = 1",
        "byteLength 255 = 2",
        "expPrice 256 = 60",
        "expPrice (modulus-1) = 1600",
        "exitWhy [95,95,10,0] 14 = some .noGas",
        "exitWhy [97,1,0,96,2,10,0] 115 = some .stop",
        "digestInput (Ghost.VMMemory.back [2,1]) [42,43,44,45] = [42,43]",
        "digestInput (Ghost.VMMemory.back [0,1]) [42,43] = [43]",
        "digestWord {account with digest:=fun _ => modulus+5} [1] = modulus+5",
        "charged [96,33,95,32,0] 100 = some 53",
        "exitWhy [96,33,95,32,0] 52 = some .stop",
        "exitWhy [96,1,95,25,32,0] 100 = some .noGas",
        "flagged none 0 = true",
        "flagged (some 0) 0 = false",
        "flagged (some 1) 2 = true",
        "cutoff (program [0]) 1 (start (program [0]) 5) = some 5",
        "cancelWhy [96,42,86] 63 1 = some .badJump",
        "cancelWhy [96,42,86] 63 2 = some .stop",
        "cancelWhy [95,96,4,87,254] 57 2 = some .invalid",
        "cancelWhy [91,86] 100 0 = some .stop",
        "cancelWhy [95,86] 9 0 = some .stop",
        "cancelWhy [95,95,253] 100 0 = some .stop",
        "cancelWhy [95,95,243] 100 0 = some .stop",
        "cancelLeft [91,95,86] 100 6 = some 78",
        "cancelLeft [95,86] 10 0 = some 8",
        "cancelLeft [95,95,87] 14 2 = some 10",
        "supported (program [255]) = false",
        "exitWhy [255] 100 = some .noGas",
        "releasePrice book (releaseAt 11) = 5000",
        "releasePrice book (releaseAt 11 [11]) = 5100",
        "releasePrice book (releaseAt 14) = 32600",
        "releasePrice book (releaseAt 16 [16]) = 5000",
        "releasePrice book (releaseAt (2^160+11)) = 32600",
        "releasePrice emptyBook (releaseAt 16) = 32600",
        "blockedRelease emptyBook 11 = true",
        "releaseExit 11 7600 = some (.released 11)",
        "releaseExit 11 7599 = some .policy",
        "releaseExit 16 32599 = some (.released 16)",
        "releaseExit 16 32600 = some .noGas",
        "routed 12 10 (.released 12) 12 10 = 0",
        "routed 12 10 (.released 11) 12 10 = 10",
        "routed 12 10 (.released 11) 11 2 = 10",
        "routed 12 10 (.released 11) 11 (modulus-10) = modulus",
        "routed 12 10 (.released 11) 14 2 = 12",
        "observedGas .policy = 920",
        "storage .policy = 0",
        "events (.released 11) = []",
        "share 11 11 17 + share 11 11 3 = 17",
    )
    # Prove each negation in the kernel. Printing failed reductions of entire
    # VM traces uses much more memory than checking the negated statements.
    test = work / "WrongFlow.lean"
    test.write_text(setup + "".join(f"example : ¬ ({claim}) := by decide +kernel\n" for claim in claims))
    log = bridge["run"]([*bridge["LEAN"], test.name], work, LEAN_PATH=str(work))
    require(not log.strip(), "Unexpected negative control output")
    print(f"Refuted {len(claims)} false VM flow and settlement claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected flow modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name not in GENERATED:
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed flow module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost VM flow and settlement results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
