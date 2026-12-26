"""Check the ordered journal against the accepted VMStateful transactions."""

import os
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE.parent / "vmshared/check.py"))
bridge, examples = shared["bridge"], shared["examples"]
require, compile_module = shared["require"], shared["compile_module"]
PREREQUISITES = {
    "vmstateful": ("StatefulObserved",),
    "vmshared": shared["MODULES"][:shared["MODULES"].index("SharedObserved")],
}
MODULES = (
    "RevisionLocal RevisionModel RevisionCursors RevisionSeed RevisionPayment RevisionExecution "
    "RevisionObserved RevisionChecks RevisionEvidence RevisionDirty"
).split()
REQUIRED = {"Ghost.VMRevisions." + name for name in (
    "regular deniedLocal flatChild single suffix compared dispatched finished before setup inner returned "
    "final cursors identifiers seedValid prefixEntries preserved initialParent initialChild targetAddress "
    "prepare prepared access chargedAccounts transferEntries transferOffset childSuffix parentSuffix "
    "retainedPrefix undo validCharge validEntry undoChild undoParent executeTrace bothRestored "
    "append checkedSegments counts journals ordinaryCallsPair storagePair childFailurePair "
    "parentFailurePair readsPair protectionPair controlPair executions "
    "ordinaryCalls storage childFailure parentFailure reads protection control compiled "
    "paired indexed readback correspondence entryCost childFailed parentFailed childSuccess receiptSuccess "
    "massAppend massOne recorded edited unrecorded reversed rewound rolledBack counted retained seedCounts "
    "checkpoints recount checkPoint knownEntries observedDirties"
).split()}


def prerequisites(work, checked=None):
    shared["prerequisites"](work, checked)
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
            if name not in ("StatefulObserved", "SharedTable"):
                shutil.copyfile(source, dest)
            require(dest.read_bytes() == source.read_bytes(), f"Changed prerequisite {name}")
            if reuse:
                require((root / source.name).read_bytes() == source.read_bytes(),
                        f"Different checked {package} module {name}")
                shutil.copyfile(root / f"{name}.olean", work / f"{name}.olean")
            else:
                compile_module(work, name)


def changed_sources(work):
    # Evaluate the emitted journal operations directly without importing
    # any result proved for the ordinary projection.
    setup = """import Snapshot
open Ghost.Rollback
def save (e : Entry) := (record {} e {}).ledger.dirties 7
def remove (e : Entry) := (unrecord {dirties := fun _ => 1} e).dirties 7
"""
    cases = {
        "balanceChange": ("a _ => some a", "_ _ => none", "7 12", 1),
        "nonceChange": ("a _ => some a", "_ _ => none", "7 0", 1),
        "storageChange": ("a _ _ => some a", "_ _ _ => none", "7 12 53", 1),
        "transientStorageChange": ("_ _ _ => none", "a _ _ => some a", "7 12 53", 0),
    }
    claims = {
        name: [f"save (.{name} {args}) = {marked}", f"remove (.{name} {args}) = {1-marked}"]
        for name, (_, _, args, marked) in cases.items()
    }
    examples(work, "Baseline.lean", setup, sum(claims.values(), []), str(work), True)
    baseline = (work / "snapshot/Snapshot.lean").read_text()
    for name, (original, changed, _, _) in cases.items():
        root = work / name
        actual = (root / "Snapshot.lean").read_text()
        old, new = f"| .{name} {original}", f"| .{name} {changed}"
        require(baseline.count(old) == 1 and actual == baseline.replace(old, new),
                f"Check changed {name} owner")
        search = os.pathsep.join((str(root), str(work)))
        log = bridge["run"]([*bridge["LEAN"], "-o", "Snapshot.olean", "Snapshot.lean"], root,
                            LEAN_PATH=search)
        require(not log.strip(), f"Unexpected output compiling changed {name}")
        examples(root, "Mutation.lean", setup, claims[name], search)
    print(f"Rejected {len(cases)} changed projections on append and undo.")


def negatives(work):
    setup = """import RevisionDirty
open Ghost.VMRevisions
open Ghost.VMFlow (addressLabel)
def seen (i : Nat) (test : Series → Bool) := (samples[i]?.map (fun x => test x.2)).getD false
def changed (i : Nat) (f : Series → Series) :=
  match Ghost.VMStateful.observed[i]?, samples[i]? with
  | some t, some (name,j) => agrees t (name,f j)
  | _, _ => false
def has (p : Point) (e : Atom) := p.entries.contains e
"""
    claims = (
        "Ghost.VMRevisions.compare [] ordinary",
        "Ghost.VMRevisions.compare Ghost.VMStateful.ordinaryCalls []",
        "tally [.balance 3 8,.nonce 3 1,.store 4 3 5] 3 = 3",
        "tally [.log 1,.refund 11,.slot 2 1,.temp 2 1 3,.account 2] 2 = 1",
        "mass [.storageChange 3 1 0,.storageChange 3 1 1] 3 = 1",
        "changed 0 (fun s => {s with initial := {s.initial with payer := 1}})",
        "changed 0 (fun s => {s with initial := {s.initial with entries := s.initial.entries.reverse}})",
        "changed 0 (fun s => {s with charged := {s.charged with entries := s.charged.entries.dropLast}})",
        "changed 1 (fun s => {s with entering := {s.entering with indices := [2,10]}})",
        "changed 1 (fun s => {s with entering := {s.entering with ids := ⟨2,[1,0]⟩}})",
        "changed 1 (fun s => {s with entering := {s.entering with entries := s.charged.entries}})",
        "changed 8 (fun s => {s with attempted := {s.attempted with target := 3}})",
        "changed 8 (fun s => {s with attempted := {s.attempted with entries := s.attempted.entries.drop 1}})",
        "changed 16 (fun s => {s with returned := s.attempted})",
        "changed 16 (fun s => {s with returned := s.charged})",
        "changed 24 (fun s => {s with finishing := s.final})",
        "changed 26 (fun s => {s with final := s.initial})",
        "changed 40 (fun s => {s with attempted := s.entering})",
        "seen 0 (fun s => s.initial.indices == [0])",
        "seen 0 (fun s => has s.initial (.nonce (addressLabel 21) 1))",
        "seen 0 (fun s => !has s.initial (.balance (addressLabel 21) 4000101))",
        "seen 0 (fun s => s.charged.caller == 2)",
        "seen 0 (fun s => s.entering.entries != s.charged.entries)",
        "seen 0 (fun s => s.charged.ids.ids == [0,1])",
        "seen 1 (fun s => s.charged.entries.length == 6)",
        "seen 1 (fun s => has s.charged (.balance 0x1031 41))",
        "seen 1 (fun s => !has s.entering (.balance (addressLabel 22) 77))",
        "seen 1 (fun s => s.entering.target == 0)",
        "seen 1 (fun s => s.attempted.indices == [2,10])",
        "seen 3 (fun s => s.returned.target == 0)",
        "seen 4 (fun s => has s.charged (.account 0x1031))",
        "seen 5 (fun s => has s.attempted (.slot 0x1031 1))",
        "seen 6 (fun s => s.entering.entries.length == 6)",
        "seen 7 (fun s => s.final.target == 2)",
        "seen 8 (fun s => !has s.attempted (.store 0x1031 1 13))",
        "seen 8 (fun s => !has s.attempted (.refund 9600))",
        "seen 8 (fun s => has s.attempted (.temp 0x1031 0 1))",
        "seen 8 (fun s => s.attempted != s.returned)",
        "seen 9 (fun s => s.final.caller == 2)",
        "seen 10 (fun s => s.returned.target == 2)",
        "seen 11 (fun s => s.returned.target == 1)",
        "seen 12 (fun s => s.entering.indices == [2,8])",
        "seen 13 (fun s => s.returned.target == 1)",
        "seen 14 (fun s => s.final.indices == [2])",
        "seen 15 (fun s => s.final.entries.length == 13)",
        "seen 16 (fun s => has s.returned (.balance 0x1031 41))",
        "seen 16 (fun s => !has s.returned (.account 0x1031))",
        "seen 16 (fun s => s.returned.ids.next == 1)",
        "seen 16 (fun s => s.returned.ids.ids == [0,1])",
        "seen 17 (fun s => s.final.caller == 0)",
        "seen 18 (fun s => s.attempted.target == 0)",
        "seen 19 (fun s => s.returned.target == 2)",
        "seen 20 (fun s => s.returned.entries == s.initial.entries)",
        "seen 21 (fun s => s.returned == s.attempted)",
        "seen 22 (fun s => s.attempted.entries == s.entering.entries)",
        "seen 23 (fun s => s.returned.target == 0)",
        "seen 24 (fun s => s.returned != s.attempted)",
        "seen 24 (fun s => s.final.entries.isEmpty)",
        "seen 24 (fun s => s.final.indices == [2])",
        "seen 25 (fun s => s.final.payer == 0)",
        "seen 26 (fun s => s.final.ids.next == 1)",
        "seen 26 (fun s => s.final.ids.ids == [0])",
        "seen 27 (fun s => s.returned.caller == 2)",
        "seen 28 (fun s => s.final.target == 4)",
        "seen 29 (fun s => s.final.entries == s.initial.entries)",
        "seen 30 (fun s => s.final.entries == s.finishing.entries)",
        "seen 31 (fun s => s.final.target == 0)",
        "seen 32 (fun s => s.entering.entries != s.charged.entries)",
        "seen 33 (fun s => s.entering.target == 1)",
        "seen 34 (fun s => has s.returned (.slot 0x1031 0))",
        "seen 35 (fun s => s.final.ids.ids == [0,1])",
        "seen 36 (fun s => s.returned.entries == s.attempted.entries)",
        "seen 37 (fun s => s.returned.entries != s.attempted.entries)",
        "seen 38 (fun s => !has s.attempted (.refund 4800))",
        "seen 39 (fun s => has s.returned (.refund 4800))",
        "seen 40 (fun s => has s.attempted (.store 0x1031 0 11))",
        "seen 40 (fun s => !has s.attempted (.slot 0x1031 0))",
        "seen 41 (fun s => has s.attempted (.temp 0x1031 0 0))",
        *(f"seen {i} (fun s => s.attempted.entries != s.entering.entries)" for i in range(42,48)),
        "seen 48 (fun s => s.final.target == 1)",
        "seen 49 (fun s => s.returned.target == 2)",
        "seen 50 (fun s => s.final.caller == 2)",
        "seen 51 (fun s => s.returned == s.attempted)",
        "seen 52 (fun s => s.final.ids.ids == [0])",
        "seen 53 (fun s => s.final.entries.length == 13)",
        "seen 54 (fun s => s.finishing != s.final)",
        "seen 55 (fun s => s.finishing == s.final)",
    )
    test = work / "WrongRevision.lean"
    test.write_text(setup + "".join(f"example : ¬ ({claim}) := by decide +kernel\n" for claim in claims))
    log = bridge["run"]([*bridge["LEAN"], test.name], work, LEAN_PATH=str(work))
    require(not log.strip(), "Unexpected negative control output")
    print(f"Refuted {len(claims)} false journal claims.")


def main(work):
    require(set(MODULES) == {p.stem for p in HERE.glob("*.lean")}, "Unexpected journal modules")
    prerequisites(work)
    names = set()
    for name in MODULES:
        source = work / f"{name}.lean"
        original = HERE / source.name
        if name != "RevisionObserved":
            shutil.copyfile(original, source)
        require(source.read_bytes() == original.read_bytes(), f"Changed journal module {name}")
        names.update(compile_module(work, name))
    require(names == REQUIRED, f"Review checked theorem inventory {names ^ REQUIRED}")
    changed_sources(work)
    negatives(work)
    print(f"Checked {len(names)} Ghost journal results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
