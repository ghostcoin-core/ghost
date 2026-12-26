"""Extract the value routes and observe staged and retained state."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
rules = runpy.run_path(str(HERE / "translate.py"))
PINS = {
    "core/ghostpriv/commit.go": "2765ca84f495fe5bfcc966f8521be4b9d896eed063f62bb38217eb7587f62947",
    "core/ghostpriv/reveal.go": "650c1e28bfab5bbc826cc8ccddb50ac16fde5669470f1935de00cd5fa7f62aa7",
    "core/ghostpriv/escrow.go": "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14",
    "core/ghostpriv/policy_reveal.go": "e7bc761bc3d3a621b56c4f30cacf008324e902e9027dbad98a686deb890ae1e3",
    "core/ghostpriv/policy_action.go": "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c",
    "core/evm.go": "4b5a6e0f0eeea8b88082c69457706a641f1b63f99faf4a238db7fea632a35334",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "consensus/randomx/consensus.go": "0d05c15b9ed4ca6e15e95ef163830803c41e908c643a145b19417c5e3beaf045",
}

# Each changed body must translate, then fail the named concrete
# comparison in Lean. A malformed input or a type error is a test failure.
CHANGED = [
    ("ApplyCommit", "st.SubBalance", "st.AddBalance", "CoinIn 7 11"),
    ("appendCommit", "SlotTotalIn", "SlotTotalOut", "CoinIn 7 11"),
    ("ApplyDataCommit", "st.SubBalance", "st.AddBalance", "DataIn 7"),
    ("ApplyDataCommit", "SlotTotalIn", "SlotTotalOut", "DataIn 7"),
    ("applyCheckedReveal", "SlotTotalOut", "SlotTotalIn", "CoinOut 7 8 9 10 3"),
    ("applyCheckedReveal", "new(uint256.Int).Add(r.Out, r.Fee)", "r.Out", "CoinOut 7 8 9 10 3"),
    ("applyCheckedReveal", "new(uint256.Int).Add(r.Out, r.Fee)", "r.Fee", "CoinOut 7 8 9 10 3"),
    ("applyCheckedReveal", "st.AddBalance(r.Recipient, r.Out)", "st.AddBalance(env.Header.Coinbase, r.Out)", "CoinOut 7 8 9 10 3"),
    ("applyCheckedReveal", "st.AddBalance(r.Recipient, r.Out)", "st.SubBalance(r.Recipient, r.Out)", "CoinOut 7 8 9 10 3"),
    ("applyCheckedReveal", "st.AddBalance(env.Header.Coinbase, fee.Tip)", "st.AddBalance(r.Recipient, fee.Tip)", "CoinOut 7 8 9 10 3"),
    ("applyCheckedReveal", "st.AddBalance(env.Header.Coinbase, fee.Tip)", "st.AddBalance(env.Header.Coinbase, r.Fee)", "CoinOut 7 8 9 10 3"),
    ("ApplyDataReveal", "SlotTotalOut", "SlotTotalIn", "DataOut 7 8"),
    ("ApplyDataReveal", "st.AddBalance", "st.SubBalance", "DataOut 7 8"),
    ("OpenEscrowSlot", "SlotTotalOut", "SlotTotalIn", "Open 9"),
    ("OpenEscrowSlot", "SlotTotalEscrow", "SlotTotalOut", "Open 9"),
    ("PayEscrowSlot", "subTotal(", "addTotal(", "Pay 7 9"),
    ("PayEscrowSlot", "st.AddBalance", "st.SubBalance", "Pay 7 9"),
    ("RecommitEscrowSlot", "subTotal(", "addTotal(", "Recommit 9"),
    ("CloseEscrowSlot", "subTotal(", "addTotal(", "Close 9"),
    ("DebitEscrowSlot", "subTotal(", "addTotal(", "Action 7 9 3"),
    ("SettleAction", "st.AddBalance", "st.SubBalance", "Action 7 9 3"),
    ("ApplyPolicyReveal", "SlotTotalOut", "SlotTotalIn", "PolicyFee 7 9 3"),
    ("ApplyPolicyReveal", "st.AddBalance", "st.SubBalance", "PolicyFee 7 9 3"),
    ("ApplyPolicyReveal", "env.Header.Coinbase, fee.Tip", "env.Header.Coinbase, r.Fee", "PolicyFee 7 9 3"),
    ("Transfer", "db.SubBalance", "db.AddBalance", "Transfer 7 8 9"),
    ("Transfer", "db.AddBalance", "db.SubBalance", "Transfer 7 8 9"),
    ("Transfer", "sender, amount", "recipient, amount", "Transfer 7 8 9"),
    ("Transfer", "recipient, amount", "sender, amount", "Transfer 7 8 9"),
    ("buyGas", "st.state.SubBalance", "st.state.AddBalance", "Purchase 7 offer"),
    ("refundGas", "st.state.AddBalance", "st.state.SubBalance", "Refund 7 8 offer usage"),
    ("TransitionDb", "st.state.AddBalance", "st.state.SubBalance", "Refund 7 8 offer usage"),
    ("TransitionDb", "st.state.AddBalance(st.evm.Context.Coinbase, fee)", "st.state.AddBalance(st.msg.From, fee)", "Refund 7 8 offer usage"),
    ("Finalize", "state.AddBalance", "state.SubBalance", "Reward .fast 1 7"),
]

# Structural changes must fail extraction even without the digest check.
REJECT = [
    ("ApplyCommit", "appendCommit(st, height, c)", "appendCommit(st, height+1, c)"),
    ("ApplyCommit", "st.SubBalance(from, c.Value)", "st.SetBalance(from, c.Value)"),
    ("ApplyCommit", "st.SubBalance(from, c.Value)", "st.SubBalance(from, c.F)"),
    ("appendCommit", "addTotal(st,", "addTotal(other,"),
    ("appendCommit", "addTotal(st, SlotTotalIn, c.Value); err != nil", "addTotal(st, SlotTotalIn, c.Value); err == nil"),
    ("ApplyDataCommit", "addTotal(st, SlotTotalIn, DataReserve); err != nil", "addTotal(st, SlotTotalIn, DataReserve); err == nil"),
    ("ApplyDataCommit", "st.SubBalance(from, DataReserve)", "st.SubBalance(from, DataReserve); st.SubBalance(from, DataReserve)"),
    ("applyCheckedReveal", "st.AddBalance(r.Recipient, r.Out)", "if false { st.AddBalance(r.Recipient, r.Out) }"),
    ("applyCheckedReveal", "addTotal(st, SlotTotalOut", "addTotal(st, SlotTotalOld"),
    ("ApplyDataReveal", "addTotal(st, SlotTotalOut, DataReserve); err != nil", "addTotal(st, SlotTotalOut, DataReserve); err == nil"),
    ("OpenEscrowSlot", "Out:          new(uint256.Int).Set(s.Out)", "Out:          new(uint256.Int).Set(s.Height)"),
    ("OpenEscrowSlot", "SlotTotalEscrow, slot.Out", "SlotTotalEscrow, slot.Paid"),
    ("PayEscrowSlot", "subTotal(st, SlotTotalEscrow", "subTotal(st, SlotTotalOut"),
    ("PayEscrowSlot", "st.AddBalance(dest, amount)", "other.AddBalance(dest, amount)"),
    ("RecommitEscrowSlot", "new(uint256.Int).Set(amount)", "new(uint256.Int).Set(s.Out)"),
    ("CloseEscrowSlot", "new(uint256.Int).Set(s.Remaining)", "new(uint256.Int).Set(s.Out)"),
    ("DebitEscrowSlot", "subTotal(st, SlotTotalEscrow, debit)", "subTotal(st, SlotTotalEscrow, s.Out)"),
    ("ApplyPolicyReveal", "if !r.Out.IsZero() {", "if r.Out.IsZero() {"),
    ("ApplyPolicyReveal", "OpenEscrowSlot(st, r.Marker,", "OpenEscrowSlot(st, r.Root,"),
    ("SettleAction", "slot.Policy, a.Marker, a.Debit", "slot.Policy, a.Marker, a.ExpectedRemaining"),
    ("Transfer", "db.SubBalance(sender, amount)", "db.SubBalance(sender, amount); db.SubBalance(sender, amount)"),
    ("buyGas", "st.state.SubBalance(st.msg.From, mgvalU256)", "st.state.SubBalance(st.msg.From, amountOwed)"),
    ("preCheck", "return st.buyGas()", "return nil"),
    ("TransitionDb", "st.preCheck()", "st.skip()"),
    ("TransitionDb", "msg.From, st.dataCommit", "msg.From, st.commit"),
    ("TransitionDb", "st.refundGas(vars.RefundQuotient)", "st.refundGas(vars.RefundQuotientEIP3529)"),
    ("TransitionDb", "fee.Mul(fee, effectiveTipU256)", "fee.Mul(fee, gasUsed)"),
    ("refundGas", "st.state.AddBalance(st.msg.From, remaining)", "st.state.AddBalance(st.msg.From, balance)"),
    ("Finalize", "header.Number.Uint64()", "header.Time"),
    ("ApplyCommit", "height uint64", "height uint32"),
    ("ApplyCommit", "appendCommit(st, height, c); err != nil", "appendCommit(st, height, c); err == nil"),
    ("applyCheckedReveal", "st.RevertToSnapshot(snap)", "st.RevertToSnapshot(0)"),
    ("ApplyPolicyReveal", "st.RevertToSnapshot(snap)", "st.RevertToSnapshot(1)"),
    ("SettleAction", "st.RevertToSnapshot(snap)", "st.RevertToSnapshot(2)"),
    ("OpenEscrowSlot", "Remaining:    new(uint256.Int).Set(s.Out)", "Remaining:    new(uint256.Int).Set(s.Height)"),
    ("RecommitEscrowSlot", "st.RevertToSnapshot(snap)", "st.RevertToSnapshot(0)"),
    ("appendCommit", "snap := st.Snapshot()", "snap := 0"),
    ("ApplyDataCommit", "snap := st.Snapshot()", "snap := 0"),
    ("applyCheckedReveal", "snap := st.Snapshot()", "snap := 0"),
    ("ApplyDataReveal", "snap := st.Snapshot()", "snap := 0"),
    ("OpenEscrowSlot", "snap := st.Snapshot()", "snap := 0"),
    ("RecommitEscrowSlot", "snap := st.Snapshot()", "snap := 0"),
    ("ApplyPolicyReveal", "snap := st.Snapshot()", "snap := 0"),
    ("SettleAction", "snap := st.Snapshot()", "snap := 0"),
]


def changed(text, function, old, new):
    start = re.search(r"^func (?:\([^\n]+?\) )?" + function + r"\(", text, re.M).start()
    end = text.find("\nfunc ", start)
    if end == -1:
        end = len(text)
    body = text[start:end]
    if body.count(old) != 1:
        raise SystemExit(f"Review edit in {function} for {old}")
    return text[:start] + body.replace(old, new) + text[end:]


def extract(node, work, stage):
    files = [node / name for name in PINS]
    for path, digest in zip(files, PINS.values()):
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit("Review value routes in " + path.name)

    tool = stage / "project"
    subprocess.run(["go", "build", "-o", tool, HERE / "project.go"], check=True,
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})

    def translate(paths):
        tree = json.loads(subprocess.check_output([tool, *paths]))
        return rules["project"](tree)

    def edit(name, old, new):
        i = rules["SHAPE"][name][0]
        copy = stage / files[i].name
        copy.write_text(changed(files[i].read_text(), name, old, new))
        return translate(files[:i] + [copy] + files[i+1:])

    baseline = translate(files)
    target = work / "ValueRoutes.lean"
    target.write_text(baseline)
    if target.read_bytes() != (HERE / target.name).read_bytes():
        raise SystemExit("Review the posted monetary calls")

    variants = []
    for i, (fn, old, new, example) in enumerate(CHANGED):
        altered = edit(fn, old, new)
        rule = "node" + example.split()[0]
        before, after = [
            next(line for line in text.split("\n\n") if line.startswith("def " + rule + " "))
            for text in (baseline, altered)
        ]
        if before == after:
            raise SystemExit(f"Unchanged {rule} after editing {fn}")
        variants.append(after.replace("def " + rule, f"def variant{i}", 1))
    (work / "alternatives.txt").write_text("\n\n".join(variants))
    for case in REJECT:
        try:
            edit(*case)
        except (KeyError, ValueError):
            continue
        raise SystemExit(f"Missing refusal for {case}")
    print(f"Translated {len(variants)} changes and rejected {len(REJECT)} structural controls.")


def observe(node, work):
    target = node / "core/ghostpriv/value_post_record_test.go"
    if target.exists():
        raise SystemExit("Value overlay already present")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    output = work / "ValueObserved.lean"
    log = subprocess.run(
        ["go", "test", "-mod=readonly", "-count=1", "-timeout=3m", "-overlay", overlay,
         "-v", "-run", "^TestValuePostings$", "./core/ghostpriv"], cwd=node, text=True,
        env={**os.environ, "GHOST_VALUE_RECORD": str(output)}, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT)
    print(log.stdout, end="", flush=True)
    if log.returncode or log.stdout.count("--- PASS: TestValuePostings (") != 1:
        raise SystemExit("Missing value observations")
    if output.read_bytes() != (HERE / output.name).read_bytes():
        raise SystemExit("Changed balance or counter observations")


def project(node, work):
    work.mkdir()
    with TemporaryDirectory(dir=work) as stage:
        extract(node, work, Path(stage))
    observe(node, work)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
