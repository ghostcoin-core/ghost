"""Translate counter operations from the selected Go statements into Lean."""

import re


def require(test, label):
    if not test:
        raise ValueError(f"Unsupported counter operation in {label}")


def match(line, template, *patterns):
    parts = template.split("@")
    require(len(parts) == len(patterns) + 1, "template")
    pattern = re.escape(parts[0])
    for p, s in zip(patterns, parts[1:]):
        pattern += f"({p})" + re.escape(s)
    result = re.fullmatch(pattern, line)
    require(result, line)
    return result.groups()


def body(ast, name, signature, count, receiver=""):
    lines = ast[name]
    require(lines[:2] == [receiver, signature] and len(lines) == count + 2, name)
    return lines[2:]


def block(lines):
    return "\n".join(lines)


def chain(ast, method):
    compare = method == "Lt"
    plus = method != "Sub" and not compare
    with_flag = method == "AddOverflow"
    if compare:
        left, right = "z", "x"
        steps = body(ast, method, "func(x *Int) bool", 5, "z *Int")
        require(steps[-1] == "return carry != 0", method)
    else:
        left, right = "x", "y"
        ret = "(*Int, bool)" if with_flag else "*Int"
        init, *steps = body(ast, method, "func(x, y *Int) " + ret, 6, "z *Int")
        require(init == "var carry uint64", method)
        require(steps[-1] == ("return z, carry != 0" if with_flag else "return z"), method)
    code = []
    for i, name in enumerate("abcd"):
        out = "_" if compare else f"z[{i}]"
        flag = "_" if method in ("Sub", "Add") and i == 3 else "carry"
        assign = ":=" if compare and i == 0 else "="
        a, b, f = match(steps[i],
                         f"{out}, {flag} {assign} bits.{'Add' if plus else 'Sub'}64"
                         f"({left}[@], {right}[@], @)", "[0-3]", "[0-3]", "0|1|carry")
        require(f != "carry" or i > 0, method)
        x, y = "abcd"[int(a)], "abcd"[int(b)]
        carry = "abcd"[i-1] + ".2" if f == "carry" else f
        op = "plus64" if plus else "minus64"
        code.append(f"  let {name} := {op} x.{x} y.{y} {carry}")
    return block(code)


def translate_ops(ast):
    require(ast["Int"] == ["Int [4]uint64"], "word type")
    read = body(ast, "SetBytes32", "func(in []byte) *Int", 6, "z *Int")
    write = body(ast, "Bytes32", "func() [32]byte", 6, "z *Int")
    require(read[0] == "_ = in[31]" and read[-1] == "return z", "read framing")
    require(write[0] == "var b [32]byte" and write[-1] == "return b", "write framing")
    parse, emit = [None] * 4, []
    for i, name in enumerate(("first", "second", "third", "fourth")):
        section = f"[{8*i}:{8*(i+1)}]"
        idx, = match(read[i+1], f"z[@] = binary.BigEndian.Uint64(in{section})", "[0-3]")
        parse[int(idx)] = f"uint64 b.{name}"
        idx, = match(write[i+1], f"binary.BigEndian.PutUint64(b{section}, z[@])", "[0-3]")
        emit.append("bigEndian x." + "abcd"[int(idx)])
    require(all(parse), "limb coverage")
    require(ast["Slot"] == ["", "func(i uint64) common.Hash", "var h common.Hash",
                            "binary.BigEndian.PutUint64(h[24:], i)", "return h"], "slot encoding")
    gt = body(ast, "Gt", "func(x *Int) bool", 1, "z *Int")
    u, v = match(gt[0], "return @.Lt(@)", "[zx]", "[zx]")
    gt_args = " ".join({"z": "x", "x": "y"}[k] for k in (u, v))
    slots = []
    for name in ("In", "Out", "Escrow"):
        const = "SlotTotal" + name
        require(ast[const][0] == "const", const)
        val, = match(ast[const][1], const + " = @", "[0-9]+")
        require(int(val) < 2**64, const)
        slots.append(f"def total{name} : Limb := {val}")
    return f"""import TotalBytes

namespace Ghost.TotalWords

def set32 (b : StorageWord) : Counter :=
  ⟨{", ".join(parse)}⟩

def bytes32 (x : Counter) : StorageWord :=
  ⟨{", ".join(emit)}⟩

def slot (i : Limb) : StorageWord :=
  ⟨blank, blank, blank, bigEndian i⟩

def addOverflow (x y : Counter) : Counter × Flag :=
{chain(ast, "AddOverflow")}
  (⟨a.1, b.1, c.1, d.1⟩, d.2)

def sub (x y : Counter) : Counter :=
{chain(ast, "Sub")}
  ⟨a.1, b.1, c.1, d.1⟩

def ltFlag (x y : Counter) : Flag :=
{chain(ast, "Lt")}
  d.2

def gtFlag (x y : Counter) : Flag := ltFlag {gt_args}

{block(slots)}

end Ghost.TotalWords
"""


def translate_access(ast):
    require(ast["PrivTotalsAccount"] == [
        "var", 'PrivTotalsAccount = common.HexToAddress("0x67686f7374000000000000000000000000000006")'
    ], "totals address")
    getter = "new(uint256.Int).SetBytes32(st.GetState(ghost.PrivTotalsAccount, @).Bytes())"
    read = getter.replace("@", "ghosttree.Slot(SlotTotal@)")
    a, b, ret = body(ast, "Totals", "func(st StateDB) (in, out *uint256.Int)", 3)
    require(ret == "return in, out", "read order")
    asset = "In|Out|Escrow"
    incoming, = match(a, "in = " + read, asset)
    outgoing, = match(b, "out = " + read, asset)
    reserve, = body(ast, "TotalEscrow", "func(st StateDB) *uint256.Int", 1)
    held, = match(reserve, "return " + read, asset)
    init, test, ret = body(ast, "Hidden", "func(st StateDB) (*uint256.Int, error)", 3)
    require(init == "in, out := Totals(st)", "hidden setup")
    args = {"in": "pair.1", "out": "pair.2"}
    a, b = match(test, 'if @.Gt(@) { return nil, fmt.Errorf("%w: total out %v above total in %v", '
                 'ErrTotals, out, in) }', "in|out", "in|out")
    c, d = match(ret, "return new(uint256.Int).Sub(@, @), nil", "in|out", "in|out")
    signature = "func(st StateDB, slot uint64, v *uint256.Int) error"
    add = body(ast, "addTotal", signature, 8)
    sub = body(ast, "subTotal", signature, 5)
    for lines in (add, sub):
        require(lines[:2] == ["key := ghosttree.Slot(slot)",
                              "cur := " + getter.replace("@", "key")], "load")
        require(lines[-1] == "return nil", "return")
    require(add[2] == "sum, overflow := new(uint256.Int).AddOverflow(cur, v)", "sum")
    inv, = match(add[3], 'if @overflow { return fmt.Errorf("%w: slot %d overflows", '
                 'ErrTotals, slot) }', "!?")
    carry_test = "=" if inv else "≠"
    require(add[4] == "if !st.Exist(ghost.PrivTotalsAccount) { "
            "st.CreateAccount(ghost.PrivTotalsAccount) }", "create account")
    nonce, = match(add[5], "if st.GetNonce(ghost.PrivTotalsAccount) == 0 { "
                   "st.SetNonce(ghost.PrivTotalsAccount, @) }", "[0-9]+")
    require(int(nonce) < 2**64, "nonce")
    put = "st.SetState(ghost.PrivTotalsAccount, key, common.Hash(@.Bytes32()))"
    require(add[6] == put.replace("@", "sum"), "write sum")
    f, g = match(sub[2], 'if @.Gt(@) { return fmt.Errorf("%w: slot %d below zero", '
                 'ErrTotals, slot) }', "cur|v", "cur|v")
    x, y = match(sub[3], put.replace("@", "new(uint256.Int).Sub(@, @)"), "cur|v", "cur|v")
    return f"""import TotalState

namespace Ghost.TotalWords

def totals (s : Store) : Counter × Counter :=
  (load s (slot total{incoming}), load s (slot total{outgoing}))

def held (s : Store) : Counter := load s (slot total{held})

def hidden (s : Store) : Option Counter :=
  let pair := totals s
  if (gtFlag {args[a]} {args[b]}).val ≠ 0 then none else some (sub {args[c]} {args[d]})

def created (s : Store) : Store := if s.isNone then some empty else s

def activated (s : Store) : Account :=
  let a := atAccount (created s)
  if a.nonce = 0 then {{a with nonce := {nonce}}} else a

def addTotal (s : Store) (i : Limb) (v : Counter) : Option Account :=
  let key := slot i
  let cur := load s key
  let sum := addOverflow cur v
  if sum.2.val {carry_test} 0 then none
  else some (write (activated s) key (bytes32 sum.1))

def subTotal (s : Store) (i : Limb) (v : Counter) : Option Account :=
  let key := slot i
  let cur := load s key
  if (gtFlag {f} {g}).val ≠ 0 then none
  else some (write (atAccount s) key (bytes32 (sub {x} {y})))

end Ghost.TotalWords
"""
