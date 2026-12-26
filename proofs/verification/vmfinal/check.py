"""Kernel-check public replay through storage finalization and observed disk readback."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent / "vmsiblings/check.py"))
revision = prior["prior"]
shared = revision["shared"]
state = runpy.run_path(str(HERE.parent / "statefinal/check.py"))
bridge = prior["bridge"]
require, compile_module = prior["require"], prior["compile_module"]
PREREQUISITES = {
    "vmshared": (shared, shared["MODULES"][:shared["MODULES"].index("SharedObserved")]),
    "vmrevisions": (revision, ("RevisionLocal", "RevisionModel", "RevisionCursors")),
    "vmsiblings": (prior, prior["MODULES"][:prior["MODULES"].index("SiblingTrials")]),
    "statefinal": (state, ("SlotValues SlotRules SlotReads SlotBatch SlotFlush StateValues StateRules "
                          "StateReady StateExecute StateHistory").split()),
}
MODULES = (
    "FinalScript FinalJournal FinalAccount FinalViews FinalDirty FinalMessage FinalHistory "
    "FinalContinuity FinalPayer FinalTrials FinalComposition FinalSummary FinalObserved FinalChecks FinalEvidence"
).split()
REQUIRED = {"Ghost.VMFinal." + name for name in (
    "empty store combine unwind replay originalRead owned family ownStore otherStore oneEdit linked "
    "imageHead imagePatch openImage Opened.equal Opened.boundary Opened.getters Opened.updates "
    "Opened.written Opened.original booted beginViews execute reverted visible "
    "markEdit marks selected Execution.dirty baseline accountPrice purchase admitted played chargedOnce "
    "processed Follows.finished Follows.totals Follows.pool Follows.readback independence "
    "cleanCell nextCells connected Follows.neighbors Follows.count failedInputs "
    "Kept.trans kept separate feeJournal included Follows.payments "
    "consecutive reportAppend splitAt uniqueSteps unique receiptLists finished "
    "correspondence Replay.determined Replay.result Replay.totals burnCharges Replay.conservation bounds counts compiled "
    "canonical checkpoint balances"
).split()}


def prerequisites(work):
    shared["prerequisites"](work)
    for package, (script, modules) in PREREQUISITES.items():
        root = work.parent / package
        reuse = all((root / f"{name}.olean").is_file() and (root / f"{name}.lean").is_file()
                    for name in modules)
        print(f"{'Reusing' if reuse else 'Rebuilding'} {len(modules)} {package} prerequisites.")
        for name in modules:
            source = script["HERE"] / f"{name}.lean"
            dest = work / source.name
            if name not in ("SharedTable", "SlotRules", "StateRules"):
                shutil.copyfile(source, dest)
            require(dest.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
            if reuse:
                require((root / source.name).read_bytes() == source.read_bytes(),
                        f"Different checked {package} module {name}")
                shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
            else:
                compile_module(work, name)


def negatives(work):
    setup = """import FinalEvidence
open Ghost.VMFinal
open Ghost.VMCalls (Work)

def seen (i : Nat) (test : Observed → Bool) :=
  (observations[i]?.map test).getD false
def changed (f : Message → Message) :=
  (messages.head?.map (fun x => (evaluate layout first (f x)).isSome)).getD false
def sample (body : Work) :=
  run .trie false 1 (boot first.images).parent.cells body
def revertedChild : Work :=
  .pair (.edit (.storage 1 0 44)) (.scope true (.edit (.storage 1 0 77)))
def noop : Work := .edit (.storage 1 0 9)
"""
    claims = (
        "changed (fun x => {x with limit := 83743})",
        "changed (fun x => {x with limit := first.pool + 1})",
        "changed (fun x => {x with cap := 6})",
        "changed (fun x => {x with tip := 21})",
        "changed (fun x => {x with cuts := [(0,40)]})",
        "changed (fun x => {x with cuts := [(20,0)]})",
        "changed (fun x => {x with stop := 0,cuts := []})",
        "(sample noop).entries == [(0,9)]",
        "(sample noop).stores.isEmpty",
        "(sample revertedChild).entries == [(0,9),(0,44)]",
        "(sample revertedChild).stores.length == 1",
        "(sample (.scope true revertedChild)).entries == [(0,9)]",
        "((sample revertedChild).cells 0).dirty == some 77",
        "((sample (.scope true revertedChild)).cells 0).dirty == some 44",
        "((sample (.scope true revertedChild)).cells 0).dirty == none",
        "!(sample (.edit (.storage 2 0 44))).stores.isEmpty",
        "seen 0 (fun o => o.parent.journal.length == 2)",
        "seen 0 (fun o => o.peer.journal == [(0,11),(0,71)])",
        "seen 0 (fun o => o.parent.exit == o.parent.settled)",
        "seen 0 (fun o => !o.peer.next.waiting)",
        "seen 0 (fun o => o.output == [11,0,93,71])",
        "seen 1 (fun o => o.status || !o.logs.isEmpty)",
        "seen 1 (fun o => o.counter != 0 || !o.peer.journal.isEmpty)",
        "seen 1 (fun o => o.parent.stores.head?.map Store.original == some 9)",
        "seen 1 (fun o => o.peer.stores.head?.map Store.original == some 11)",
        "seen 1 (fun o => o.parent.next.keys.head?.map SlotRead.latest == some 7)",
        "seen 1 (fun o => o.peer.next.keys.head?.map SlotRead.original == some 0)",
        "seen 2 (fun o => o.peer.journal == [(0,71),(0,0)])",
        "seen 2 (fun o => o.parent.settled == o.parent.next)",
        "seen 2 (fun o => o.parent.next.waiting || o.peer.next.waiting)",
        "seen 2 (fun o => o.parent.next.keys.head?.map SlotRead.latest == some 44)",
        "seen 2 (fun o => o.counter == 4800)",
        "seen 3 (fun o => o.status || !o.logs.isEmpty)",
        "seen 3 (fun o => o.remaining != 0 || o.charged != 220000)",
        "seen 3 (fun o => o.parent.stores.head?.map Store.original == some 44)",
        "seen 3 (fun o => o.peer.next.keys.head?.map SlotRead.latest == some 12)",
        "seen 4 (fun o => o.peer.journal == [(0,42),(0,0)])",
        "seen 4 (fun o => o.parent.journal == [(0,0),(0,0)])",
        "seen 4 (fun o => o.logs.head?.map (·.index) == some 0)",
        "seen 5 (fun o => !o.parent.journal.isEmpty || !o.peer.journal.isEmpty)",
        "seen 5 (fun o => o.parent.stores.isEmpty || o.peer.stores.isEmpty)",
        "seen 5 (fun o => o.parent.next.keys.head?.map SlotRead.latest == some 7)",
        "seen 6 (fun o => o.counter == 0 || o.remaining == o.left)",
        "seen 6 (fun o => o.peer.journal.length == 2 || o.parent.journal.isEmpty)",
        "seen 6 (fun o => o.peer.next == o.peer.settled)",
        "seen 6 (fun o => o.parent.next.waiting || o.peer.next.waiting)",
        "seen 6 (fun o => o.parent.next.keys.head?.map SlotRead.latest == some 0)",
        "seen 6 (fun o => o.peer.next.keys.head?.map SlotRead.latest == some 44)",
        "seen 6 (fun o => o.logs.head?.map (·.index) == some 10)",
        "seen 6 (fun o => o.nonce == 6 || o.charged == o.cumulative)",
        "seen 6 (fun o => o.pool + o.cumulative != 2500000)",
        "seen 6 (fun o => o.payer + o.beneficiary == 50000130)",
    )
    test = work / "WrongFinal.lean"
    test.write_text(setup + "".join(f"example : ¬ ({claim}) := by decide +kernel\n" for claim in claims))
    log = bridge["run"]([*bridge["LEAN"], test.name], work, LEAN_PATH=str(work))
    require(not log.strip(), "Unexpected negative control output")
    print(f"Refuted {len(claims)} false VM finalization claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected VM finalization modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name != "FinalObserved":
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed VM finalization module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    state["drift"](work / "storage")
    negatives(work)
    print(f"Checked {len(names)} Ghost VM finalization results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
