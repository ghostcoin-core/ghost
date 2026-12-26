"""Regenerate account rules and compile local StateDB observations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/state/journal.go": "43efab8be85f1e21f1325a81041a6fa0ee171576a2a7259ec546753fa845822a",
    "core/state/statedb.go": "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8",
    "core/state/state_object.go": "14dced452c9bbcdea8172acba4381a33b72c2be219d431c7dac51fd2e2b266e5",
    "core/types/state_account.go": "1300c376b6e282fe720f55c4ca54ce27bc832736b9265e48cc11fc32e168b6b3",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "core/evm.go": "4b5a6e0f0eeea8b88082c69457706a641f1b63f99faf4a238db7fea632a35334",
    "core/vm/evm.go": "b7120a2b152501fd557ab7191aaf9a1875dfa5b6cd38e7e920322d9c23081587",
    "core/vm/interface.go": "bc093b2b68af88a161b7a233451b92dde461a3cf97016e501dfd1d49e11c5685",
    "core/state_processor.go": "425192e57710ac245158745079d365891af36e5e8e47bbf7789a40cc6ea7845e",
    "core/ghost_account_tx_test.go": "b50731e38885d0848e823d750fab3badfe5e5810cb2173cea415345f342401e0",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
    "core/vm/gas_table.go": "bf4ef2e04949d028b5ecaa8df0e1a210b11ad9e19298cfeb807837cf4ce29f47",
    "core/vm/operations_acl.go": "73c8c8012af563845332169536aec08f3375b6be3048d888e754854508a44faa",
}
MODULES = ("AccountRules", "AccountCalls")
TESTS = ("AccountJournalStates", "AccountJournalCalls")


def controls(node, work, tool, baseline):
    # These changes apply only to copies of the sources after pin checks.
    changed = work / "modified"
    for name in PINS:
        target = changed / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((node / name).read_bytes())
    db = "core/state/statedb.go"
    obj = "core/state/state_object.go"
    journal = "core/state/journal.go"
    tx = "core/state_transition.go"
    edits = (
        (db, "obj != nil && !obj.deleted", "obj != nil && obj.deleted", None),
        (db, "prev != nil && !prev.deleted", "prev != nil && prev.deleted", None),
        (db, "if !prevdestruct {", "if prevdestruct {", None),
        (db, "prevAccountOriginExist: ok,", "prevAccountOriginExist: false,", "StateDB.createObject"),
        (db, "newObj.setBalance(prev.data.Balance)", "newObj.setBalance(nil)", "StateDB.CreateAccount"),
        (db, "if stateObject.created {", "if !stateObject.created {", None),
        (db, "s.nextRevisionId++", "s.nextRevisionId--", "StateDB.Snapshot"),
        (db, "s.validRevisions = s.validRevisions[:idx]",
         "s.validRevisions = s.validRevisions[:idx+1]", "StateDB.RevertToSnapshot"),
        (db, "s.validRevisions[i].id >= revid", "s.validRevisions[i].id > revid",
         "StateDB.RevertToSnapshot"),
        (db, "obj.selfDestructed || (deleteEmptyObjects && obj.empty())",
         "obj.selfDestructed && (deleteEmptyObjects && obj.empty())", None),
        (db, "s.refund += gas", "s.refund -= gas", "StateDB.AddRefund"),
        (obj, "if s.empty() {", "if !s.empty() {", None),
        (obj, "if s.address == ripemd {", "if s.address != ripemd {", None),
        (obj, "new(uint256.Int).Add(s.Balance(), amount)",
         "new(uint256.Int).Sub(s.Balance(), amount)", None),
        (obj, "new(uint256.Int).Sub(s.Balance(), amount)",
         "new(uint256.Int).Add(s.Balance(), amount)", None),
        (obj, "new(uint256.Int).Set(s.data.Balance)", "s.data.Balance", "stateObject.SetBalance"),
        (obj, "s.data.Nonce = nonce", "s.data.Nonce = 0", "stateObject.setNonce"),
        (journal, "j.dirties[*addr]++", "j.dirties[*addr]--", None),
        (journal, "j.dirties[*addr]--", "j.dirties[*addr]++", None),
        (journal, "i >= snapshot; i--", "i > snapshot; i--", "journal.revert"),
        (journal, "if !ch.prevdestruct {", "if ch.prevdestruct {", None),
        (journal, "if ch.prevAccountOriginExist {", "if !ch.prevAccountOriginExist {", None),
        (journal, "if ch.prevStorageOrigin != nil {", "if ch.prevStorageOrigin == nil {", None),
        (journal, "s.getStateObject(*ch.account).setBalance(ch.prev)",
         "s.getStateObject(*ch.account).setBalance(nil)", "balanceChange.revert"),
        ("core/evm.go", "db.SubBalance(sender, amount)", "db.AddBalance(sender, amount)", None),
        ("core/evm.go", "db.AddBalance(recipient, amount)", "db.AddBalance(sender, amount)", None),
        ("core/vm/evm.go", "if err != nil {\n\t\tevm.StateDB.RevertToSnapshot(snapshot)\n\t\tif err != ErrExecutionReverted {\n\t\t\tgas = 0\n\t\t}\n\t\t//",
         "if err == nil {\n\t\tevm.StateDB.RevertToSnapshot(snapshot)\n\t\tif err != ErrExecutionReverted {\n\t\t\tgas = 0\n\t\t}\n\t\t//", None),
        (tx, "st.state.SubBalance(st.msg.From, mgvalU256)", "st.state.AddBalance(st.msg.From, mgvalU256)", None),
        (tx, "st.state.GetNonce(sender.Address())+1", "st.state.GetNonce(sender.Address())+2",
         "StateTransition.TransitionDb"),
        (tx, "st.state.AddBalance(st.msg.From, remaining)",
         "st.state.AddBalance(st.evm.Context.Coinbase, remaining)", None),
        (tx, "st.state.AddBalance(st.evm.Context.Coinbase, fee)",
         "st.state.AddBalance(st.msg.From, fee)", None),
    )
    for path, old, new, reason in edits:
        source = changed / path
        text = source.read_text()
        if text.count(old) != 1:
            raise SystemExit(f"Review account control {old}")
        source.write_text(text.replace(old, new))
        result = subprocess.run([tool, changed], capture_output=True, check=False)
        source.write_text(text)
        if reason:
            if result.returncode == 0 or f"account mapping: {reason}".encode() not in result.stderr:
                raise SystemExit(f"Expected {reason} to reject {new}")
        elif result.returncode != 0 or result.stdout == baseline:
            raise SystemExit(f"Expected changed rules for {new}")
        elif new == "if ch.prevdestruct {":
            (changed / "AccountRules.lean").write_bytes(result.stdout.split(b"-- Next module\n")[0])
    print(f"Checked {len(edits)} account journal source controls.", flush=True)


def project(node, work):
    for path, expected in PINS.items():
        if sha256((node / path).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Review account projection for {path}")
    work.mkdir()
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-o", tool, HERE / "project.go"], check=True,
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
    data = subprocess.check_output([tool, node])
    for content, name in zip(data.split(b"-- Next module\n"), MODULES, strict=True):
        path = work / f"{name}.lean"
        if content != (HERE / path.name).read_bytes():
            raise SystemExit(f"Review generated {name} projection")
        path.write_bytes(content)
    controls(node, work, tool, data)

    mapping = {}
    for target, source in (
        ("core/state/account_journal_verify_test.go", "record_test.go"),
        ("core/account_fee_journal_verify_test.go", "record_fee_test.go"),
    ):
        if (node / target).exists():
            raise SystemExit(f"Account overlay path exists: {target}")
        mapping[str(node / target)] = str(HERE / source)
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": mapping}))
    states = work / "AccountObserved.lean"
    payments = work / "AccountPayments.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./core/state", "./core",
    ], cwd=node, text=True, check=False, stdout=subprocess.PIPE,
        env={**os.environ, "GHOST_ACCOUNT_ROWS": str(states), "GHOST_ACCOUNT_CALLS": str(payments)})
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    for path in (states, payments):
        if path.read_bytes() != (HERE / path.name).read_bytes():
            raise SystemExit(f"Compiled observations changed in {path.name}")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
