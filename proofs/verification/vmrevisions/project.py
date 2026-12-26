"""Observe journal entries for the unmodified stateful test corpus."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE.parent / "vmshared/project.py"))
stateful = shared["prior"]
PINS = shared["PINS"]


def build(node, work):
    sources = []
    for package, entry in (("vmstack", "stackProjection"), ("vmmemory", "memoryProjection"),
                           ("vmcalls", "callProjection"), ("vmflow", "flowProjection"),
                           ("vmstateful", "statefulProjection"), ("vmshared", "sharedProjection")):
        source = (HERE.parent / package / "project.go").read_text()
        if source.count("func main() {") != 1:
            raise SystemExit(f"Review projection entry {entry}")
        dest = work / f"{entry}.go"
        dest.write_text(source.replace("func main() {", f"func {entry}() {{"))
        sources.append(dest)
    for source in (HERE.parent / "vmcalls/storage.go", HERE / "project.go"):
        dest = work / source.name
        shutil.copyfile(source, dest)
        sources.append(dest)
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-mod=readonly", "-o", tool, *sources],
                   cwd=node, check=True)
    return tool


def observe(node, work):
    # Wrap the tracer only in the temporary Go test. Re-run the entire
    # original observation and compare it byte for byte with its baseline.
    tests = stateful["HERE"] / "record_test.go"
    text = tests.read_text()
    source = "tr := &statefulTrace{flowTrace: &flowTrace{t: t}, state: st}"
    replacement = "tr := &revisionTrace{name: p.name, statefulTrace: " + source.split(" := ")[1] + "}"
    if text.count(source) != 1:
        raise SystemExit("Review the stateful observer")
    traced = work / "traced_test.go"
    traced.write_text(text.replace(source, replacement))
    files = {
        node / "core/zz_verified_flow_test.go": shared["flow"]["HERE"] / "record_test.go",
        node / "core/zz_verified_stateful_test.go": traced,
        node / "core/zz_verified_revision_test.go": HERE / "record_test.go",
        node / "core/state/zz_verified_shared.go": shared["HERE"] / "revision.go",
        node / "core/state/zz_verified_journal.go": HERE / "journal.go",
    }
    if any(p.exists() for p in files):
        raise SystemExit("Existing journal observation overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(p): str(s) for p, s in files.items()}}))
    rows = work / "RevisionObserved.lean"
    old = work / "StatefulObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestRevisionProjection$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_VM_STATEFUL": str(old), "GHOST_VM_REVISIONS": str(rows)},
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestRevisionProjection (") != 1:
        raise SystemExit("Missing journal observation test")
    if old.read_bytes() != (stateful["HERE"] / old.name).read_bytes():
        raise SystemExit("Different baseline call results")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed journal observations")


def controls(node, work, tool):
    changed = work / "modified"
    for name in PINS:
        dest = changed / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(node / name, dest)
    state = "core/state/statedb.go"
    obj = "core/state/state_object.go"
    journal = "core/state/journal.go"
    host = "core/vm/evm.go"
    interpreter = "core/vm/interpreter.go"
    transition = "core/state_transition.go"
    guards = (
        (transition, "st.state.SubBalance(st.msg.From, mgvalU256)", "st.state.SubBalance(st.msg.From, nil)", "StateTransition.buyGas"),
        (transition, "return st.buyGas()", "return nil", "StateTransition.preCheck"),
        (transition, "if err := st.preCheck();", "if err := st.buyGas();", "StateTransition.TransitionDb"),
        (state, "return stateObject.Nonce()", "return 0", "StateDB.GetNonce"),
        (state, "stateObject.SetNonce(nonce)", "stateObject.SetNonce(0)", "StateDB.SetNonce"),
        (obj, "prev:    s.data.Nonce", "prev:    nonce", "stateObject.SetNonce"),
        (obj, "s.data.Nonce = nonce", "s.data.Nonce = 0", "stateObject.setNonce"),
        (obj, "return s.data.Nonce", "return 1", "stateObject.Nonce"),
        (state, "prev: s.refund", "prev: gas", "StateDB.AddRefund"),
        (state, "prev: s.refund", "prev: gas", "StateDB.SubRefund"),
        (state, "if prev == value", "if prev != value", "StateDB.SetTransientState"),
        (state, "if slotMod {", "if !slotMod {", "StateDB.AddSlotToAccessList"),
        (state, "al.AddSlot(el.Address, key)", "s.AddSlotToAccessList(el.Address, key)", "StateDB.Prepare"),
        (state, "txhash: s.thash", "txhash: common.Hash{}", "StateDB.AddLog"),
        (state, "revision{id, s.journal.length()}", "revision{id, 0}", "StateDB.Snapshot"),
        (state, "s.validRevisions[:idx]", "s.validRevisions[:idx+1]", "StateDB.RevertToSnapshot"),
        (journal, "i >= snapshot", "i > snapshot", "journal.revert"),
        (host, "CaptureEnd(ret, startGas-gas, err)", "CaptureEnd(ret, 0, nil)", "EVM.Call"),
        (host, "CaptureExit(ret, startGas-gas, err)", "CaptureExit(ret, 0, nil)", "EVM.Call"),
        (host, "CaptureEnter(STATICCALL,", "CaptureEnter(CALL,", "EVM.StaticCall"),
        (host, "CaptureExit(ret, startGas-gas, err)", "CaptureExit(ret, 0, nil)", "EVM.StaticCall"),
        (interpreter, "if !logged {", "if logged {", "EVMInterpreter.Run"),
        (interpreter, "CaptureState(pcCopy,", "CaptureState(pc,", "EVMInterpreter.Run"),
        (interpreter, "CaptureState(pc,", "CaptureState(pcCopy,", "EVMInterpreter.Run"),
    )
    for name, old, new, label in guards:
        path = changed / name
        data = path.read_text()
        receiver, method = label.split(".")
        begin = data.index(f"{receiver}) {method}(")
        if old not in data[begin:]:
            raise SystemExit(f"Missing control in {name}: {old}")
        path.write_text(data[:begin] + data[begin:].replace(old, new, 1))
        result = subprocess.run([tool, changed, changed], text=True, capture_output=True, check=False)
        path.write_text(data)
        if result.returncode == 0 or f"VM stack projection: {label}" not in result.stderr:
            raise SystemExit(f"Check changed source {label}: {result.stderr}")

    # Let the actual snapshot projector translate changed entry owners.
    # Check the semantic consequences separately in Lean.
    path = changed / journal
    data = path.read_text()
    snapshot = work / "snapshot"
    variants = ("balanceChange", "nonceChange", "storageChange", "transientStorageChange")
    for name in variants:
        old, new = "return ch.account", "return nil"
        if name == "transientStorageChange":
            old, new = new, old
        begin = data.index(f"func (ch {name}) dirtied()")
        path.write_text(data[:begin] + data[begin:].replace(old, new, 1))
        rows = subprocess.check_output([snapshot / "project", changed])
        path.write_text(data)
        if rows == (snapshot / "Snapshot.lean").read_bytes():
            raise SystemExit(f"Ignored changed dirty entry {name}")
        dest = work / name
        dest.mkdir(exist_ok=True)
        (dest / "Snapshot.lean").write_bytes(rows)
    print(f"Checked {len(guards)} journal source controls and projected {len(variants)} changed owners.")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review journal projection after a change to {name}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = shared["differences"](work)
    if changed:
        raise SystemExit(f"Changed VM projections {changed}")
    print(f"Checked {len(PINS)} pinned sources and {len(shared['MODULES'])} projections.")
    shared["flow"]["prerequisites"](node, work)
    controls(node, work, tool)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
