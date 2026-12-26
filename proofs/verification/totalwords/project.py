"""Check the node, fixed-width arithmetic library and compiled state transitions."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
translator = runpy.run_path(str(HERE / "translate.py"))
routes = runpy.run_path(str(HERE / "routes.py"))["routes"]
PRIV = "core/ghostpriv/ghostpriv.go"
COIN = "core/ghostpriv/reveal.go"
COMMIT = "core/ghostpriv/commit.go"
ESCROW = "core/ghostpriv/escrow.go"
POLICY = "core/ghostpriv/policy_reveal.go"
SLOTS = "core/ghosttree/tree.go"
ADDRESS = "params/ghost/privaccounts.go"
WORD = "uint256.go"
BYTES = "conversion.go"
PINS = {
    ESCROW: "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14",
    COMMIT: "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958",
    COIN: "737b7ad9d7050d0bfdb645d8c7396c31205bb69efa0813c855f1cc49e2aefc50",
    POLICY: "9c9dd346e22f5da7a858fc6a6bd31dfdbaaa955046e0f61237f72192ffae6f4f",
    PRIV: "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
    SLOTS: "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    ADDRESS: "cb2ebd85515b943d94d279374967e9681bd7201eb6fc810dc60e2bbf5132f9f7",
    WORD: "7848d64190af94acedbd7afd83a5ac04127896da9f0e5aae4b0573c5b3509c88",
    BYTES: "cd9b65c7e9a882bacdbdee3a39d0e02f740c9717a429e5dc4c758a2dea8b7b79",
    "core/state/statedb.go": "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8",
    "core/state/state_object.go": "14dced452c9bbcdea8172acba4381a33b72c2be219d431c7dac51fd2e2b266e5",
}

# Retranslate each of these modifications to the actual Go declarations.
# check.py tests a distinguishing observation against each changed program.
CHANGES = {
    "unchecked": (WORD, "bits.Add64(x[1], y[1], carry)", "bits.Add64(x[1], y[1], 0)", "func (z *Int) Add("),
    "width": (PRIV, "range w[:20]", "range w[:19]"),
    "reserve": (PRIV, "250_000_000_000_000_000", "250_000_000_000_000_001"),
    "coin": (COIN, "need.Gt(hidden)", "hidden.Gt(need)"),
    "data": (COIN, "DataReserve.Gt(hidden)", "hidden.Gt(DataReserve)"),
    "policy": (POLICY, "need.Gt(hidden)", "hidden.Gt(need)"),
    "opening": (ESCROW, "SlotTotalOut, slot.Out", "SlotTotalIn, slot.Out"),
    "paid": (POLICY, "SlotTotalOut, r.Fee", "SlotTotalEscrow, r.Fee"),
    "coinIn": (COMMIT, "SlotTotalIn, c.Value", "SlotTotalOut, c.Value"),
    "coinOut": (COIN, "SlotTotalOut, new(uint256.Int).Add", "SlotTotalIn, new(uint256.Int).Add"),
    "dataIn": (COMMIT, "SlotTotalIn, DataReserve", "SlotTotalOut, DataReserve"),
    "dataOut": (COIN, "SlotTotalOut, DataReserve", "SlotTotalIn, DataReserve"),
    "paySlot": (ESCROW, "subTotal(", "addTotal(", "func PayEscrowSlot("),
    "debitSlot": (ESCROW, "subTotal(", "addTotal(", "func DebitEscrowSlot("),
    "closeSlot": (ESCROW, "subTotal(", "addTotal(", "func CloseEscrowSlot("),
    "backSlot": (ESCROW, "subTotal(", "addTotal(", "func RecommitEscrowSlot("),
    "add": (WORD, "bits.Add64(x[1], y[1], carry)", "bits.Add64(x[1], y[1], 0)", "func (z *Int) AddOverflow("),
    "sub": (WORD, "bits.Sub64(x[1], y[1], carry)", "bits.Sub64(x[1], y[1], 0)", "func (z *Int) Sub("),
    "borrow": (WORD, "bits.Sub64(z[3], x[3], carry)", "bits.Sub64(z[2], x[3], carry)", "func (z *Int) Lt("),
    "greater": (WORD, "return x.Lt(z)", "return z.Lt(x)"),
    "encoding": (WORD, "PutUint64(b[24:32], z[0])", "PutUint64(b[24:32], z[1])"),
    "slot": (PRIV, "SlotTotalEscrow = 2", "SlotTotalEscrow = 1"),
    "reader": (PRIV, "Slot(SlotTotalIn)).Bytes()", "Slot(SlotTotalOut)).Bytes()"),
    "escrow": (PRIV, "Slot(SlotTotalEscrow)).Bytes()", "Slot(SlotTotalIn)).Bytes()"),
    "order": (PRIV, "if out.Gt(in) {", "if in.Gt(out) {"),
    "hidden": (PRIV, ".Sub(in, out), nil", ".Sub(out, in), nil"),
    "activate": (PRIV, "st.SetNonce(ghost.PrivTotalsAccount, 1)", "st.SetNonce(ghost.PrivTotalsAccount, 2)"),
    "carry": (PRIV, "if overflow {", "if !overflow {", "func addTotal("),
    "guard": (PRIV, "if v.Gt(cur) {", "if cur.Gt(v) {"),
    "debit": (PRIV, ".Sub(cur, v).Bytes32()", ".Sub(v, cur).Bytes32()"),
}
REJECT = [
    (PRIV, "if len(w) != 32", "if len(w) == 32", "func readAmount("),
    (WORD, "z.SetBytes32(buf[l-32:])", "z.SetBytes32(buf[l-31:])"),
    (COIN, "ErrRevealBackstop, err)", "ErrRevealMarker, err)", "func checkRevealFields("),
    (POLICY, "keepDecodedProof", "transferDecodedProof", "func CheckPolicyReveal("),
    (POLICY, "transferDecodedProof", "keepDecodedProof", "func ApplyPolicyReveal("),
    (POLICY, "if !r.Out.IsZero() {", "if r.Out.IsZero() {", "func ApplyPolicyReveal("),
    (POLICY, "r.Fee); err != nil", "r.Out); err != nil", "func ApplyPolicyReveal("),
    (ESCROW, "Set(s.Remaining)", "Set(s.Paid)", "func CloseEscrowSlot("),
    (ESCROW, "Set(amount)", "Set(s.Out)", "func RecommitEscrowSlot("),
    (ESCROW, "st.RevertToSnapshot(snap)", "return err", "func RecommitEscrowSlot("),
    (ESCROW, "SlotTotalEscrow, debit", "SlotTotalEscrow, amount", "func DebitEscrowSlot("),
    (WORD, "type Int [4]uint64", "type Int [8]uint64"),
    (WORD, "func (z *Int) AddOverflow(x, y *Int)", "func (z *Int) AddOverflow(y, x *Int)"),
    (WORD, "return z, carry != 0", "return z, carry == 0", "func (z *Int) AddOverflow("),
    (WORD, "z[3], _ = bits.Sub64(x[3]", "z[2], _ = bits.Sub64(x[3]", "func (z *Int) Sub("),
    (WORD, "return carry != 0", "return carry == 0"),
    (BYTES, "z[3] = binary.BigEndian.Uint64(in[0:8])", "z[2] = binary.BigEndian.Uint64(in[0:8])"),
    (BYTES, "z[0] = binary.BigEndian.Uint64(in[24:32])", "z[0] = binary.LittleEndian.Uint64(in[24:32])"),
    (SLOTS, "binary.BigEndian.PutUint64(h[24:], i)", "binary.BigEndian.PutUint64(h[16:], i)"),
    (ADDRESS, "00000006", "00000008"),
    (PRIV, "return in, out", "return out, in"),
    (PRIV, "if !st.Exist(ghost.PrivTotalsAccount)", "if st.Exist(ghost.PrivTotalsAccount)"),
    (PRIV, "if st.GetNonce(ghost.PrivTotalsAccount) == 0", "if st.GetNonce(ghost.PrivTotalsAccount) != 0"),
    (PRIV, "sum, overflow := new(uint256.Int).AddOverflow(cur, v)", "sum, overflow := cur.AddOverflow(cur, v)"),
    (PRIV, "common.Hash(sum.Bytes32())", "common.Hash(v.Bytes32())"),
    (PRIV, 'fmt.Errorf("%w: slot %d below zero", ErrTotals, slot)', "nil"),
    (PRIV, "st.CreateAccount(ghost.PrivTotalsAccount)", "return nil"),
]

def paths(node):
    pkg = json.loads(subprocess.check_output(
        ["go", "list", "-mod=readonly", "-json", "github.com/holiman/uint256"], cwd=node))
    dep = pkg["Module"]
    if dep["Version"] != "v1.2.4" or "Replace" in dep:
        raise SystemExit("Review the uint256 selection")
    lib = Path(pkg["Dir"])
    return {k: ((lib if k in (WORD, BYTES) else node) / k) for k in PINS}


def changed(text, old, new, scope=None):
    lo = text.index(scope) if scope else 0
    hi = text.index("\n}", lo) if scope else len(text)
    if text.count(old, lo, hi) != 1:
        raise SystemExit(f"Update drift control for {old}")
    return text[:lo] + text[lo:hi].replace(old, new) + text[hi:]


def project(node, work):
    work.mkdir()
    originals = paths(node)
    for name, path in originals.items():
        if sha256(path.read_bytes()).hexdigest() != PINS[name]:
            raise SystemExit(f"Review the counter source {name}")
    with TemporaryDirectory(dir=work) as stage:
        tool = Path(stage) / "project"
        subprocess.run(["go", "build", "-o", tool, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        selected = [WORD, BYTES, PRIV, SLOTS, ADDRESS, COIN, COMMIT, ESCROW, POLICY]

        def extract(files):
            ast = json.loads(subprocess.check_output([tool, *(files[k] for k in selected)]))
            return {"TotalOps": translator["translate_ops"](ast),
                    "TotalAccess": translator["translate_access"](ast), "TotalRoutes": routes(ast)}

        base = extract(originals)
        for name, content in base.items():
            path = work / f"{name}.lean"
            path.write_text(content)
            if path.read_bytes() != (HERE / path.name).read_bytes():
                raise SystemExit(f"Update {name} and recheck its consumers")

        def edit(name, *args):
            path = Path(stage) / Path(name).name
            path.write_text(changed(originals[name].read_text(), *args))
            return {**originals, name: path}

        for label, case in CHANGES.items():
            new = extract(edit(*case))
            diff = [k for k in new if new[k] != base[k]]
            if len(diff) != 1:
                raise SystemExit("Missing or ambiguous projection change: " + label)
            folder = work / label
            folder.mkdir()
            (folder / f"{diff[0]}.lean").write_text(new[diff[0]])
        for case in REJECT:
            files = edit(*case)
            try:
                extract(files)
            except ValueError:
                continue
            raise SystemExit(f"Expected to reject the change to {case[1]}")
        print(f"Translated {len(CHANGES)} semantic changes and rejected {len(REJECT)} structural changes.")

    target = node / "core/ghostpriv/total_words_record_test.go"
    if target.exists():
        raise SystemExit("Counter overlay already present")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    rows = work / "TotalObserved.lean"
    log = subprocess.check_output(
        ["go", "test", "-mod=readonly", "-count=1", "-timeout=3m", "-overlay", overlay, "-v",
         "-run", "^TestTotalWords$", "./core/ghostpriv"], cwd=node, text=True,
        env={**os.environ, "GHOST_TOTAL_ROWS": str(rows)})
    print(log, end="", flush=True)
    if (log.count("--- PASS: TestTotalWords (") != 1 or "matched 1032 counter calls" not in log
            or "matched 326 amount words" not in log or "matched 6 policy observations" not in log):
        raise SystemExit("Missing compiled counters")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Changed counter observations")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
