"""Compare sibling calls against the same compiled public transaction fixture."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent / "vmrevisions/project.py"))
shared, stateful = prior["shared"], prior["stateful"]
PINS = prior["PINS"]


def build(node, work):
    sources = []
    for package, entry in (("vmstack", "stackProjection"), ("vmmemory", "memoryProjection"),
                           ("vmcalls", "callProjection"), ("vmflow", "flowProjection"),
                           ("vmstateful", "statefulProjection"), ("vmshared", "sharedProjection"),
                           ("vmrevisions", "revisionProjection")):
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


def observer():
    # Keep the public transaction, database setup, receipt and commit checks.
    # In the test overlay, wrap each invocation of the existing tracer and
    # report the full sequence instead of just a single nested callback.
    source = (stateful["HERE"] / "record_test.go").read_bytes()
    if sha256(source).hexdigest() != "9d4724baf7555aaf59076102b4997d89b771bb48f96a453093b4141840b3c6e8":
        raise SystemExit("Review the stateful observer")
    text = source.decode()
    original = "tr := &statefulTrace{flowTrace: &flowTrace{t: t}, state: st}"
    wrapped = "tr := &siblingTrace{statefulTrace: " + original.split(" := ")[1] + "}"
    text = text.replace(original, wrapped)
    text = text.replace("len(tr.contacts) != 1 || tr.memory == \"\"",
                        "len(tr.rows) != len(tr.contacts) || len(tr.rows) < 2 || tr.end == \"\"")
    start = text.index("result := fmt.Sprintf(", text.index("func observeStateful("))
    end = text.index("\n}", start)
    return text[:start] + """result := fmt.Sprintf("⟨.%s,%d,%d,%s,%t,%d,%d,%d,%d,%s,%s,%s,%s,%s,%s,%s,%s⟩",
        tr.why, tr.left, tr.counter, flowBytes(tr.out), receipt.Status == types.ReceiptStatusSuccessful,
        receipt.GasUsed, receipt.CumulativeGasUsed, tr.rest, pool.Gas(), read.GetBalance(sender).ToBig(),
        read.GetBalance(miner).ToBig(), flowList(logs), flowList(tr.events), flowList(tr.rows), tr.final, durable, tr.end)
    row := fmt.Sprintf("  ⟨%q,%s,%s,%t,%d,%d,%s,%d,%s⟩", p.name, flowBytes(p.code), flowBytes(p.guest),
        p.warm, p.gas, intrinsic, flowList(tr.cuts), len(tr.events)-tr.after-1, result)
    return row, len(tr.events), tr.dispatches""" + text[end:]


def observe(node, work):
    traced = work / "traced_test.go"
    traced.write_text(observer())
    files = {
        node / "core/zz_verified_flow_test.go": shared["flow"]["HERE"] / "record_test.go",
        node / "core/zz_verified_stateful_test.go": traced,
        node / "core/zz_verified_siblings_test.go": HERE / "record_test.go",
        node / "core/state/zz_verified_siblings.go": HERE / "revision.go",
    }
    if any(p.exists() for p in files):
        raise SystemExit("Existing sibling observation overlay path")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(p): str(s) for p, s in files.items()}}))
    rows = work / "SiblingObserved.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestSiblingProjection$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_VM_SIBLINGS": str(rows)},
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestSiblingProjection (") != 1:
        raise SystemExit("Missing sibling observation test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed sibling observations")


def controls(node, work, tool):
    changed = work / "modified"
    for name in PINS:
        dest = changed / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(node / name, dest)
    rates = "params/vars/protocol_params.go"
    host = "core/vm/evm.go"
    interpreter = "core/vm/interpreter.go"
    state = "core/state/statedb.go"
    obj = "core/state/state_object.go"
    journal = "core/state/journal.go"
    # Change projections used by the replay and test their observable
    # consequences separately, without importing a baseline theorem.
    access = "core/state/access_list.go"
    transient = "core/state/transient_storage.go"
    variants = (
        (rates, "TxAccessListStorageKeyGas uint64 = 1900", "TxAccessListStorageKeyGas uint64 = 1901",
         "clear", 1, "StoreRules"),
        (rates, "SstoreSentryGasEIP2200            uint64 = 2300", "SstoreSentryGasEIP2200            uint64 = 2301",
         "sentry", 1, "StoreRules"),
        (rates, "SstoreResetGasEIP2200             uint64 = 5000", "SstoreResetGasEIP2200             uint64 = 5001",
         "reset", 1, "StoreRules"),
        (rates, "SstoreSetGasEIP2200               uint64 = 20000", "SstoreSetGasEIP2200               uint64 = 20001",
         "set", 1, "StoreRules"),
    )
    guards = (
        (access, "return true, false", "return true, true", "accessList.Contains"),
        (access, "al.slots[idx][slot]", "al.slots[0][slot]", "accessList.Contains"),
        (access, "return !addrPresent, true", "return true, true", "accessList.AddSlot"),
        (access, "return false, false", "return false, true", "accessList.AddSlot"),
        (access, "al.slots[:idx]", "al.slots[:0]", "accessList.DeleteSlot"),
        (access, "al.addresses[address] = -1", "al.addresses[address] = 0", "accessList.DeleteSlot"),
        (access, "delete(al.addresses, address)", "al.addresses[address] = -1", "accessList.DeleteAddress"),
        (transient, "t[addr][key] = value", "t[addr][value] = key", "transientStorage.Set"),
        (transient, "return val[key]", "return common.Hash{}", "transientStorage.Get"),
        (obj, "if dirty {", "if !dirty {", "stateObject.GetState"),
        (obj, "s.pendingStorage[key]", "s.dirtyStorage[key]", "stateObject.GetCommittedState"),
        (obj, "s.originStorage[key] = value", "s.originStorage[value] = key", "stateObject.GetCommittedState"),
        (obj, "prevalue: prev", "prevalue: value", "stateObject.SetState"),
        (state, "if prev == value", "if prev != value", "StateDB.SetTransientState"),
        (state, "if slotMod {", "if !slotMod {", "StateDB.AddSlotToAccessList"),
        (state, "revision{id, s.journal.length()}", "revision{id, 0}", "StateDB.Snapshot"),
        (state, "s.validRevisions[:idx]", "s.validRevisions[:idx+1]", "StateDB.RevertToSnapshot"),
        (journal, "i >= snapshot", "i > snapshot", "journal.revert"),
        (journal, "ch.key, ch.prevalue", "ch.key, ch.key", "storageChange.revert"),
        (journal, "ch.key, ch.prevalue", "ch.key, ch.key", "transientStorageChange.revert"),
        (journal, "s.refund = ch.prev", "s.refund = 0", "refundChange.revert"),
        (journal, "s.logSize--", "s.logSize++", "addLogChange.revert"),
        (host, "CaptureExit(ret, startGas-gas, err)", "CaptureExit(ret, 0, nil)", "EVM.Call"),
        (host, "CaptureExit(ret, startGas-gas, err)", "CaptureExit(ret, 0, nil)", "EVM.StaticCall"),
        (interpreter, "in.readOnly = false", "in.readOnly = true", "EVMInterpreter.Run"),
        (interpreter, "in.returnData = nil", "in.returnData = input", "EVMInterpreter.Run"),
    )
    for name, old, new, label, count, module in variants + tuple((*g, 1, None) for g in guards):
        path = changed / name
        data = path.read_text()
        begin = 0
        if not module:
            if "." in label:
                receiver, method = label.split(".")
                marker = f"{receiver}) {method}("
            else:
                marker = f"func {label}("
            begin = data.index(marker)
        if data[begin:].count(old) < count:
            raise SystemExit(f"Missing control in {name}: {old}")
        path.write_text(data[:begin] + data[begin:].replace(old, new, count))
        dest = work / label if module else changed
        dest.mkdir(exist_ok=True)
        result = subprocess.run([tool, changed, dest], text=True, capture_output=True, check=False)
        path.write_text(data)
        if module:
            if result.returncode or shared["differences"](dest) != {module}:
                raise SystemExit(f"Check changed projection {label}: {result.stderr}")
        elif result.returncode == 0 or f"VM stack projection: {label}" not in result.stderr:
            raise SystemExit(f"Check changed source {label}: {result.stderr}")
    print(f"Checked {len(variants)} changed tables and {len(guards)} sibling call controls.")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review sibling projection after a change to {name}")
    work.mkdir()
    tool = build(node, work)
    subprocess.run([tool, node, work], check=True)
    changed = shared["differences"](work)
    if changed:
        raise SystemExit(f"Changed VM projections {changed}")
    print(f"Checked {len(PINS)} pinned sources and {len(shared['MODULES'])} projections.")
    shared["flow"]["prerequisites"](node, work)
    controls(node, work, tool)
    journal = work / "journal"
    journal.mkdir()
    prior["observe"](node, journal)
    for name in ("StatefulObserved.lean", "RevisionObserved.lean"):
        shutil.copyfile(journal / name, work / name)
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
