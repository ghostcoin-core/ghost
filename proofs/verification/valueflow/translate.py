"""Translate the selected balance and counter calls in source order."""


def require(ok, name):
    if not ok:
        raise ValueError("Review posting " + name)


# Indexes select the top-level Go statement that contains the call.
# Several arms of the account transaction share a switch or an if.
SHAPE = {
    "ApplyCommit": (0, 5, [2, 3]),
    "appendCommit": (0, 15, [6]),
    "ApplyDataCommit": (0, 17, [8, 9]),
    "applyCheckedReveal": (1, 21, [10, 11, 12]),
    "ApplyDataReveal": (1, 11, [4, 5]),
    "OpenEscrowSlot": (2, 9, [4, 5]),
    "PayEscrowSlot": (2, 10, [4, 6]),
    "RecommitEscrowSlot": (2, 11, [5, 6]),
    "CloseEscrowSlot": (2, 9, [3]),
    "DebitEscrowSlot": (2, 9, [5]),
    "ApplyPolicyReveal": (3, 24, [20, 21, 22]),
    "SettleAction": (4, 8, [5, 6]),
    "Transfer": (5, 2, [0, 1]),
    "buyGas": (6, 14, [12]),
    "preCheck": (6, 9, [8]),
    "TransitionDb": (6, 22, [0, 13, 13, 13, 16, 16, 20]),
    "refundGas": (6, 8, [5]),
    "Finalize": (7, 1, [0]),
}

SIGNATURES = {
    "ApplyCommit": "func(st StateDB, height uint64, from common.Address, c *Commit) error",
    "ApplyDataCommit": "func(st StateDB, height uint64, from common.Address, c *DataCommit) error",
    "ApplyDataReveal": "func(st StateDB, env *BlockEnv, verifier Verifier, envelope []byte) error",
    "ApplyPolicyReveal": "func(st StateDB, env *BlockEnv, verifier Verifier, envelope []byte) error",
    "CloseEscrowSlot": "func(st StateDB, height uint64, policy common.Address, marker common.Hash) error",
    "DebitEscrowSlot": "func(st StateDB, height uint64, policy common.Address, marker common.Hash, debit *uint256.Int) error",
    "Finalize": "r *RandomX func(chain consensus.ChainHeaderReader, header *types.Header, state *state.StateDB, txs []*types.Transaction, uncles []*types.Header, withdrawals []*types.Withdrawal)",
    "OpenEscrowSlot": "func(st StateDB, marker common.Hash, s *EscrowSlot) error",
    "PayEscrowSlot": "func(st StateDB, height uint64, policy common.Address, marker common.Hash, dest common.Address, amount *uint256.Int) error",
    "RecommitEscrowSlot": "func(st StateDB, height uint64, policy common.Address, marker common.Hash, f common.Hash, salt [SaltSize]byte, amount *uint256.Int, note [NoteSize]byte) error",
    "SettleAction": "func(st StateDB, env *BlockEnv, a *Action, fee Fee) (*EscrowSlot, error)",
    "Transfer": "func(db vm.StateDB, sender, recipient common.Address, amount *uint256.Int)",
    "TransitionDb": "st *StateTransition func() (*ExecutionResult, error)",
    "appendCommit": "func(st StateDB, height uint64, c *Commit) error",
    "applyCheckedReveal": "func(st StateDB, env *BlockEnv, r *Reveal, fee Fee) error",
    "buyGas": "st *StateTransition func() error",
    "preCheck": "st *StateTransition func() error",
    "refundGas": "st *StateTransition func(refundQuotient uint64) uint64",
}

SNAPS = {
    "appendCommit": 1, "ApplyDataCommit": 3, "applyCheckedReveal": 1,
    "ApplyDataReveal": 2, "OpenEscrowSlot": 3, "RecommitEscrowSlot": 4,
    "ApplyPolicyReveal": 3, "SettleAction": 4,
}

ACCOUNTS = {
    "from": "payer", "sender": "payer", "st.msg.From": "payer",
    "recipient": "to", "r.Recipient": "to", "dest": "to",
    "header.Coinbase": "miner", "env.Header.Coinbase": "miner",
    "st.evm.Context.Coinbase": "miner",
}

AMOUNTS = {
    "amount": "n", "c.Value": "n", "DataReserve": "Opening.nodeReserve",
    "r.Out": "out", "r.Fee": "fee", "slot.Out": "out", "fee.Tip": "tip",
    "new(uint256.Int).Add(r.Out, r.Fee)": "(out + fee)",
    "debit": "n", "forfeited": "n",
    "mgvalU256": "(GasFees.prepay o)", "remaining": "(GasFees.returnValue o u)",
    "fee": "(GasFees.reward o u)",
    "r.params.BlockReward(header.Number.Uint64())": "(Emission.implementation p h)",
}

WRITES = {
    ("addTotal", "SlotTotalIn"): "credit",
    ("addTotal", "SlotTotalOut"): "release",
    ("addTotal", "SlotTotalEscrow"): "lock",
    ("subTotal", "SlotTotalEscrow"): "take",
}


def call(c):
    return c["Name"] + "(" + ", ".join(c["Args"] or []) + ")"


def project(ast):
    require(ast.keys() == SHAPE.keys(), "function names")
    for name, index in SNAPS.items():
        require(ast[name]["Statements"][index] == "snap := st.Snapshot()", name + " snapshot")
    for name in ("applyCheckedReveal", "ApplyPolicyReveal"):
        require(ast[name]["Statements"][SNAPS[name]+1] ==
                "fail := func(err error) error { st.RevertToSnapshot(snap) return err }",
                name + " failure")
    for name, (file, size, sites) in SHAPE.items():
        fn = ast[name]
        require(fn["Signature"] == SIGNATURES[name], name + " signature")
        require(fn["File"] == file and len(fn["Statements"]) == size, name)
        require([c["Index"] for c in fn["Calls"] or []] == sites, name)
        for c in fn["Calls"]:
            line = fn["Statements"][c["Index"]]
            require(call(c) in line, name + " statement")
            if c["Name"] in ("addTotal", "subTotal"):
                if name in ("applyCheckedReveal", "ApplyPolicyReveal"):
                    err = "return fail(err)"
                elif name in ("appendCommit", "ApplyDataCommit", "ApplyDataReveal", "OpenEscrowSlot"):
                    err = "st.RevertToSnapshot(snap) return err"
                else:
                    err = "return err"
                require(line == f"if err := {call(c)}; err != nil {{ {err} }}", name + " rollback")
            elif c["Name"].endswith("Balance") and name != "TransitionDb":
                require(line == call(c), name + " balance statement")

    def get(name, i=0):
        return ast[name]["Calls"][i]

    def one(name, i=0):
        c = get(name, i)
        fn, args = c["Name"], c["Args"]
        if fn in ("addTotal", "subTotal"):
            db, key, amount = args
            require(db == "st" and (fn, key) in WRITES, name)
            return f".post (.{WRITES[fn, key]} (words {AMOUNTS[amount]}))"
        obj, method = fn.rsplit(".", 1)
        require(obj == {"Transfer": "db", "Finalize": "state", "buyGas": "st.state",
                        "TransitionDb": "st.state", "refundGas": "st.state"}.get(name, "st"), name)
        op = {"AddBalance": ".add", "SubBalance": ".sub"}[method]
        who, amount = args
        return f"{op} {ACCOUNTS[who]} {AMOUNTS[amount]}"

    def direct(name):
        return ", ".join(one(name, i) for i in range(len(ast[name]["Calls"])))

    require(call(get("ApplyCommit")) == "appendCommit(st, height, c)", "coin input")
    require(call(get("RecommitEscrowSlot", 1)) ==
            "appendCommit(st, height, &Commit{F: f, Value: new(uint256.Int).Set(amount), Note: note, Salt: &salt})",
            "returned amount")
    require(call(get("SettleAction")) ==
            "DebitEscrowSlot(st, height, slot.Policy, a.Marker, a.Debit)", "action debit")
    require(ast["CloseEscrowSlot"]["Statements"][2] == "forfeited := new(uint256.Int).Set(s.Remaining)",
            "close amount")
    require(ast["ApplyCommit"]["Statements"][2] ==
            f"if err := {call(get('ApplyCommit'))}; err != nil {{ return err }}", "append failure")
    require(ast["RecommitEscrowSlot"]["Statements"][6] ==
            f"if err := {call(get('RecommitEscrowSlot', 1))}; err != nil "
            "{ st.RevertToSnapshot(snap) return err }", "return failure")
    require(ast["SettleAction"]["Statements"][5] ==
            f"if err := {call(get('SettleAction'))}; err != nil "
            '{ st.RevertToSnapshot(snap) return nil, fmt.Errorf("%w: %w", ErrActionDebit, err) }',
            "debit failure")
    opened = ast["ApplyPolicyReveal"]["Statements"][20]
    require(opened.startswith("if !r.Out.IsZero() { err := OpenEscrowSlot(st, r.Marker, "
                              "&EscrowSlot{Policy: r.Policy, Out: r.Out,") and
            opened.endswith("if err != nil { return fail(err) } }"), "nonempty output")
    require("Remaining: new(uint256.Int).Set(s.Out), Out: new(uint256.Int).Set(s.Out)" in
            ast["OpenEscrowSlot"]["Statements"][2],
            "slot principal")
    require(ast["preCheck"]["Statements"][-1] == "return st.buyGas()", "gas debit")
    transition = ast["TransitionDb"]
    require([call(c) for c in transition["Calls"][:-1]] == [
        "st.preCheck()",
        "ghostpriv.ApplyCommit(st.state, st.evm.Context.BlockNumber.Uint64(), msg.From, st.commit)",
        "ghostpriv.ApplyDataCommit(st.state, st.evm.Context.BlockNumber.Uint64(), msg.From, st.dataCommit)",
        "st.evm.Call(sender, st.to(), msg.Data, st.gasRemaining, value)",
        "st.refundGas(vars.RefundQuotient)", "st.refundGas(vars.RefundQuotientEIP3529)"],
        "purchase, execution and refund")
    require(transition["Statements"][20] == (
        "if st.evm.Config.NoBaseFee && msg.GasFeeCap.Sign() == 0 && msg.GasTipCap.Sign() == 0 "
        "{ } else { fee := new(uint256.Int).SetUint64(st.gasUsed()) fee.Mul(fee, effectiveTipU256) "
        + call(get("TransitionDb", -1)) + " }"),
        "non-simulation tip")

    # The ledger only retains successful helper paths. Each half of a
    # compound operation takes its arguments from the callee above.
    rules = [
        ("CoinIn (payer : Holder) (n : Nat)", one("appendCommit") + ", " + one("ApplyCommit", 1)),
        ("DataIn (payer : Holder)", direct("ApplyDataCommit")),
        ("CoinOut (to miner : Holder) (out fee tip : Nat)", direct("applyCheckedReveal")),
        ("DataOut (miner : Holder) (tip : Nat)", direct("ApplyDataReveal")),
        ("Open (out : Nat)", direct("OpenEscrowSlot")),
        ("Pay (to : Holder) (n : Nat)", direct("PayEscrowSlot")),
        ("Recommit (n : Nat)", one("RecommitEscrowSlot") + ", " + one("appendCommit")),
        ("Close (n : Nat)", one("CloseEscrowSlot")),
        ("Action (miner : Holder) (n tip : Nat)", one("DebitEscrowSlot") + ", " + one("SettleAction", 1)),
        ("PolicyFee (miner : Holder) (fee tip : Nat)",
         one("ApplyPolicyReveal", 1) + ", " + one("ApplyPolicyReveal", 2)),
        ("Transfer (payer to : Holder) (n : Nat)", direct("Transfer")),
        ("Purchase (payer : Holder) (o : GasFees.Offer)", one("buyGas")),
        ("Refund (payer miner : Holder) (o : GasFees.Offer) (u : GasFees.Usage)",
         one("refundGas") + ", " + one("TransitionDb", -1)),
        ("Reward (p : Emission.Profile) (h : Nat) (miner : Holder)", one("Finalize")),
    ]
    head = ("import ValueMachine\n\nnamespace Ghost.ValueFlow\n\n"
            "open Ghost.Opening (Holder)\nopen Ghost.TotalWords (words)\n\n")
    lines = "".join(f"def node{header} : List Op :=\n  [{body}]\n\n" for header, body in rules)
    return head + lines + "end Ghost.ValueFlow\n"
