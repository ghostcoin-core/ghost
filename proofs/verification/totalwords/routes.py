"""Compare the retained counter calls and their snapshot guards in AST order."""

from pathlib import Path
import runpy

helpers = runpy.run_path(str(Path(__file__).with_name("translate.py")))
require, match, body = (helpers[k] for k in ("require", "match", "body"))

REVERT = "st.RevertToSnapshot(snap) return err"
FAIL = "fail := func(err error) error { " + REVERT + " }"
SNAP = "snap := st.Snapshot()"


def wire(ast):
    length, check, done = body(ast, "readAmount", "func(w []byte) (*uint256.Int, error)", 3)
    require(length == 'if len(w) != 32 { return nil, fmt.Errorf("%w: %d bytes", '
            'ErrAmountRange, len(w)) }', "wire length")
    width, = match(check, "for _, b := range w[:@] { if b != 0 { return nil, ErrAmountRange } }",
                   "[0-9]+")
    require(int(width) <= 32, "wire prefix")
    require(done == "return new(uint256.Int).SetBytes(w), nil", "wire result")
    branches, ret = body(ast, "SetBytes", "func(buf []byte) *Int", 2, "z *Int")
    arms = "".join(f"case {i}: z.SetBytes{i}(buf) " for i in range(1, 32))
    require(branches == "switch l := len(buf); l { case 0: z.Clear() " + arms +
            "default: z.SetBytes32(buf[l-32:]) }" and ret == "return z", "32-byte input")
    require(ast["DataReserve"][0] == "var", "data reserve")
    reserve, = match(ast["DataReserve"][1], "DataReserve = uint256.NewInt(@)", "[0-9_]+")
    require(int(reserve) < 2**64, "reserve width")
    return width, int(reserve)


def backstop(lines, result, error, data=False):
    idx = lines.index("hidden, err := Hidden(st)")
    require(lines[idx+1] == 'if err != nil { return ' + result +
            'fmt.Errorf("%w: %w", ' + error + ', err) }', error)
    if data:
        cond = "if @.Gt(@)"
        msg = 'fmt.Errorf("%w: reserve %v, hidden %v", ErrDataRevealBackstop, DataReserve, hidden)'
        names = {"DataReserve": "reserveAmount", "hidden": "available"}
    else:
        cond = "if need := new(uint256.Int).Add(r.Out, r.Fee); @.Gt(@)"
        msg = 'fmt.Errorf("%w: out plus fee %v, hidden %v", ' + error + ', need, hidden)'
        names = {"need": "(need out fee)", "hidden": "available"}
    arg = "|".join(names)
    x, y = match(lines[idx+2], cond + " { return " + result + msg + " }", arg, arg)
    return f"(gtFlag {names[x]} {names[y]}).val"


def posting(line, amount, rollback):
    call, key = match(line, "if err := @(st, SlotTotal@, " + amount +
                      "); err != nil { " + rollback + " }", "addTotal|subTotal", "In|Out|Escrow")
    tags = {("addTotal", "In"): ".credit", ("addTotal", "Out"): ".release",
            ("addTotal", "Escrow"): ".lock", ("subTotal", "Escrow"): ".take"}
    require((call, key) in tags, "unsupported counter call")
    return tags[call, key]


def direct(ast, name, amount, effect, snapshot=None):
    lines = ast[name]
    calls = [i for i, s in enumerate(lines) if "Total(st," in s]
    require(len(calls) == 1, name)
    idx = calls[0]
    if snapshot is not None:
        require(lines[snapshot] == SNAP and snapshot < idx, name)
        if effect == "return fail(err)":
            require(lines[snapshot + 1] == FAIL, name)
    return posting(lines[idx], amount, effect)


def routes(ast):
    width, reserve = wire(ast)
    coin = backstop(ast["checkRevealFields"], "Fee{}, RevealState, ", "ErrRevealBackstop")
    require(ast["CheckPolicyReveal"][2:] ==
            ["return checkPolicyReveal(st, env, verifier, envelope, keepDecodedProof)"] and
            ast["ApplyPolicyReveal"][2] ==
            "r, fee, err := checkPolicyReveal(st, env, verifier, envelope, transferDecodedProof)",
            "shared policy reveal checks")
    policy = backstop(ast["checkPolicyReveal"], "nil, Fee{}, ", "ErrPolicyRevealBackstop")
    data = backstop(ast["checkDataReveal"], "nil, 0, Fee{}, ", "ErrDataRevealBackstop", True)
    incoming = direct(ast, "appendCommit", "c.Value", REVERT, 3)
    data_in = direct(ast, "ApplyDataCommit", "DataReserve", REVERT, 5)
    data_out = direct(ast, "ApplyDataReveal", "DataReserve", REVERT, 4)
    outgoing = direct(ast, "applyCheckedReveal", "new(uint256.Int).Add(r.Out, r.Fee)", "return fail(err)", 3)
    fee = direct(ast, "ApplyPolicyReveal", "r.Fee", "return fail(err)", 5)
    opener = ast["OpenEscrowSlot"]
    require(len(opener) == 11 and opener[5] == SNAP and
            "Out: new(uint256.Int).Set(s.Out)," in opener[4], "new reserve")
    first = posting(opener[6], "slot.Out", REVERT)
    second = posting(opener[7], "slot.Out", REVERT)
    require(ast["ApplyPolicyReveal"][22] == "if !r.Out.IsZero() { err := OpenEscrowSlot(st, r.Marker, "
            "&EscrowSlot{Policy: r.Policy, Out: r.Out, Height: height, Timestamp: env.Header.Time, "
            "ParamsHash: r.ParamsHash, ActionTag: r.ActionTag, ActionSalt: r.ActionSalt, Instr: r.Instr}) "
            "if err != nil { return fail(err) } }" and "Total(st," in ast["ApplyPolicyReveal"][23],
            "policy posting order")
    pay = direct(ast, "PayEscrowSlot", "amount", "return err")
    debit = direct(ast, "DebitEscrowSlot", "debit", "return err")
    close = direct(ast, "CloseEscrowSlot", "forfeited", "return err")
    require(ast["CloseEscrowSlot"][4] == "forfeited := new(uint256.Int).Set(s.Remaining)", "close")
    take = direct(ast, "RecommitEscrowSlot", "amount", "return err", 6)
    reenter = ast["RecommitEscrowSlot"]
    require("Total(st," in reenter[7] and reenter[8] ==
            "if err := appendCommit(st, height, &Commit{F: f, Value: new(uint256.Int).Set(amount), "
            "Note: note, Salt: &salt}); err != nil { " + REVERT + " }", "recommit order")
    return f"""import TotalAmounts

namespace Ghost.TotalWords

def readAmount (x : StorageWord) : Option Counter :=
  if highZero x {width} then some (set32 x) else none

def need (x y : Counter) : Counter :=
{helpers["chain"](ast, "Add")}
  ⟨a.1, b.1, c.1, d.1⟩

def reserveAmount := words {reserve}

def coinCompare (out fee available : Counter) : Nat := {coin}

def policyCompare (out fee available : Counter) : Nat := {policy}

def dataCompare (available : Counter) : Nat := {data}

def acceptsCoin (s : Store) (out fee : Counter) : Prop :=
  ∃ available, hidden s = some available ∧ coinCompare out fee available = 0

def acceptsPolicy (s : Store) (out fee : Counter) : Prop :=
  ∃ available, hidden s = some available ∧ policyCompare out fee available = 0

def acceptsData (s : Store) : Prop :=
  ∃ available, hidden s = some available ∧ dataCompare available = 0

def deposit (v : Counter) : List Posting := [{incoming} v]

def depositData : List Posting := [{data_in} reserveAmount]

def revealData : List Posting := [{data_out} reserveAmount]

def revealCoin (out fee : Counter) : List Posting := [{outgoing} (need out fee)]

def openSlot (out : Counter) : List Posting := [{first} out, {second} out]

def revealPolicy (out fee : Counter) : List Posting :=
  (if value out = 0 then [] else openSlot out) ++ [{fee} fee]

def operate (s : Escrow.Slot) : Escrow.Request → List Posting
  | .pay v => [{pay} (words v)]
  | .recommit v => {take} (words v) :: deposit (words v)
  | .debit _ _ v => [{debit} (words v)]
  | .close => [{close} (words s.remaining)]

end Ghost.TotalWords
"""
