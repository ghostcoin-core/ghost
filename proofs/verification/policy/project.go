// Check the selected node source as data and emit the field layout and
// slot transition used by the kernel check. No node plugin is loaded.
package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

type body []string
type source map[string]body

func show(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func read(name, digest string) source {
	b, err := os.ReadFile(filepath.Join(os.Args[1], name))
	if err != nil {
		panic(err)
	}
	if fmt.Sprintf("%x", sha256.Sum256(b)) != digest {
		panic("review ledger mapping for " + name)
	}
	file, err := parser.ParseFile(token.NewFileSet(), name, b, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	out := make(source)
	for _, d := range file.Decls {
		switch decl := d.(type) {
		case *ast.FuncDecl:
			if decl.Body != nil {
				for _, line := range decl.Body.List {
					out[decl.Name.Name] = append(out[decl.Name.Name], show(line))
				}
			}
		case *ast.GenDecl:
			for _, s := range decl.Specs {
				if v, ok := s.(*ast.ValueSpec); ok && len(v.Values) == 1 && len(v.Names) == 1 {
					out[v.Names[0].Name] = body{show(v.Values[0])}
				}
			}
		}
	}
	return out
}

func (b body) expect(index int, expected string) {
	if index >= len(b) || b[index] != expected {
		panic("expected node statement: " + expected)
	}
}
func capture(s, pattern string) []string {
	m := regexp.MustCompile("^" + pattern + "$").FindStringSubmatch(s)
	if m == nil {
		panic("review statement: " + s)
	}
	return m[1:]
}
func number(s string) int {
	v, err := strconv.Atoi(s)
	if err != nil {
		panic(err)
	}
	return v
}

type field struct {
	name                string
	word, start, length int
}

func (f field) shift() int { return 8 * (32 - f.start - f.length) }

// Match each big-endian read to the encoded field, and derive the
// corresponding divisor and shift for the 256-bit storage word.
func layout(e source, width int) {
	names := map[string]string{"ActionNonce": "nonce", "Height": "height", "Timestamp": "time", "Paid": "paid", "Out": "locked", "Remaining": "remaining", "Recommitted": "recommitted", "ActionDebits": "debits", "Forfeited": "forfeited"}
	fields := []field{{"policy", 0, 0, 20}, {"active", 0, 20, 1}}
	w := e["words"]
	w.expect(0, "var w [EscrowSlotWords]common.Hash")
	w.expect(1, "copy(w[0][0:20], s.Policy[:])")
	w.expect(2, "if s.Open { w[0][20] = 1 }")
	back := []string{"Policy: common.BytesToAddress(w[0][0:20])", "Open: w[0][20] == 1"}
	for _, line := range w[3:12] {
		m := capture(line, `(putAmount|binary\.BigEndian\.PutUint64)\(w\[([0-3])\]\[([0-9]+):([0-9]*)\], s\.([a-zA-Z]+)\)`)
		offset, word := number(m[2]), number(m[1])
		length, decoder := width, "getAmount"
		if m[0] != "putAmount" {
			length, decoder = 8, "binary.BigEndian.Uint64"
			if number(m[3]) != offset+8 {
				panic(line)
			}
		} else if m[3] != "" {
			panic(line)
		}
		back = append(back, fmt.Sprintf("%s: %s(w[%d][%d:%s])", m[4], decoder, word, offset, m[3]))
		fields = append(fields, field{names[m[4]], word, offset, length})
	}
	w.expect(12, "w[4], w[5], w[6], w[7] = s.ParamsHash, s.ActionTag, s.ActionSalt, s.Instr")
	w.expect(13, "return w")
	back = append(back, "ParamsHash: w[4]", "ActionTag: w[5]", "ActionSalt: w[6]", "Instr: w[7]")
	e["slotFromWords"].expect(0, "return &EscrowSlot{"+strings.Join(back, ", ")+"}")
	var terms [4][]string
	var decode []string
	var taken [4][32]bool
	for _, f := range fields {
		if f.name == "" || f.shift() < 0 {
			panic("invalid field")
		}
		for i := f.start; i < f.start+f.length; i++ {
			if taken[f.word][i] {
				panic("overlap")
			}
			taken[f.word][i] = true
		}
		x := fmt.Sprintf("(s.%s %% 2^%d)", f.name, 8*f.length)
		y := fmt.Sprintf("(w.w%d / 2^%d) %% 2^%d", f.word, f.shift(), 8*f.length)
		if f.name == "active" {
			x = "(if s.active then 1 else 0)"
			y = "decide (" + y + " = 1)"
		}
		terms[f.word] = append(terms[f.word], fmt.Sprintf("%s * 2^%d", x, f.shift()))
		decode = append(decode, f.name+" := "+y)
	}
	fmt.Println("def encode (s : Slot) : Words where")
	for i, t := range terms {
		fmt.Printf("  w%d := %s\n", i, strings.Join(t, " + "))
	}
	fmt.Println("  w4 := s.params\n  w5 := s.actionTag\n  w6 := s.salt\n  w7 := s.instruction")
	fmt.Println("\ndef decode (w : Words) : Slot where")
	for _, d := range decode {
		fmt.Println("  " + d)
	}
	fmt.Println("  params := w.w4\n  actionTag := w.w5\n  salt := w.w6\n  instruction := w.w7")
}

// The only three calls to take on these paths supply the counter and
// minimum. Closing consumes the whole remainder without using take.
func project(e source) {
	fields := map[string]string{"Paid": "paid", "Recommitted": "recommitted", "ActionDebits": "debits"}
	type call struct {
		fn, arg, ctor string
		at            int
	}
	var guards, effects []string
	for _, c := range []call{{"PayEscrowSlot", "amount", "pay", 2}, {"RecommitEscrowSlot", "amount", "recommit", 2}, {"DebitEscrowSlot", "debit", "debit", 3}} {
		m := capture(e[c.fn][c.at], `if err := s\.take\(`+c.arg+`, ([0-9]+), s\.([a-zA-Z]+)\); err != nil \{ return err \}`)
		field := fields[m[1]]
		if field == "" {
			panic("unknown escrow counter")
		}
		arg, vars, extra := "x", "x", ""
		guard := m[0] + " ≤ x"
		if c.ctor == "debit" {
			arg, vars, extra = "nonce expected x", "_ _ x", ", nonce := s.nonce + 1"
			guard += " ∧ nonce = s.nonce ∧ expected = s.remaining ∧ s.nonce < nonceBound - 1"
		}
		guards = append(guards, "  | ."+c.ctor+" "+arg+" => "+guard)
		effects = append(effects, "  | ."+c.ctor+" "+vars+" => {s with remaining := s.remaining-x, "+field+" := s."+field+"+x"+extra+"}")
	}
	fmt.Println(`
def enabled (s : Slot) (r : Request) : Prop :=
  s.active = true ∧ r.amount s ≤ s.remaining ∧ match r with`)
	fmt.Println(strings.Join(guards, "\n"))
	fmt.Println("  | .close => True")
	fmt.Println(`
def move (s : Slot) (r : Request) : Slot :=
  match r with`)
	fmt.Println(strings.Join(effects, "\n"))
	fmt.Println(`  | .close => {s with remaining := 0, forfeited := s.forfeited + s.remaining}

def settle (s : Slot) : Slot :=
  if s.remaining = 0 then
    {s with active := false, params := 0, actionTag := 0, salt := 0, instruction := 0}
  else s

def step (s : Slot) (r : Request) := settle (move s r)

end Ghost.Escrow`)
}

func main() {
	if len(os.Args) != 2 {
		panic("provide the node source directory")
	}
	e := read("core/ghostpriv/escrow.go", "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14")
	a := read("core/ghostpriv/policy_action.go", "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c")
	b := read("core/policy_action.go", "87d95adc01702ff17a541ec43287cf3a0fd976aaa2ec2665911306375e4dc154")
	g := read("core/ghostpriv/ghostpriv.go", "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf")
	v := read("core/vm/evm.go", "dc1c25deba360d05da65c36eb8a6f96144db1a10a4370b95a63b8af08d4775d6")
	c := read("core/ghostpriv/commit.go", "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958")
	e["putAmount"].expect(0, `w := amountOrZero(v).Bytes32()`)
	e["putAmount"].expect(1, `copy(b[:escrowAmountBytes], w[32-escrowAmountBytes:])`)
	e["getAmount"].expect(0, `return new(uint256.Int).SetBytes(b[:escrowAmountBytes])`)
	e["ReadEscrowRemaining"].expect(0, `word := st.GetState(ghost.EscrowAccount, EscrowSlotKey(marker, 1))`)
	e["ReadEscrowRemaining"].expect(1, `return getAmount(word[:])`)
	e["ReadEscrowSlot"].expect(1, `for i := range w { w[i] = st.GetState(ghost.EscrowAccount, EscrowSlotKey(marker, byte(i))) }`)
	e["ReadEscrowSlot"].expect(3, `for i := 0; i < escrowAccountedWords; i++ { if w[i] != (common.Hash{}) { exists = true } }`)
	e["ReadEscrowSlot"].expect(4, `if !exists { return nil, false }`)
	e["ReadEscrowSlot"].expect(5, `return slotFromWords(w), true`)
	e["writeEscrowSlot"].expect(3, `if old != nil { before = old.words() }`)
	e["writeEscrowSlot"].expect(4, `for i, w := range s.words() { if w != before[i] { st.SetState(ghost.EscrowAccount, EscrowSlotKey(marker, byte(i)), w) } }`)
	e["OpenEscrowSlot"].expect(0, `if s == nil || s.Out == nil || s.Out.IsZero() || s.Out.Gt(VMax) { return fmt.Errorf("%w: out of an opening", ErrEscrowAmount) }`)
	e["OpenEscrowSlot"].expect(1, `if _, ok := ReadEscrowSlot(st, marker); ok { return fmt.Errorf("%w: %x", ErrEscrowSlotExists, marker) }`)
	e["OpenEscrowSlot"].expect(2, `slot := &EscrowSlot{Policy: s.Policy, Open: true, Remaining: new(uint256.Int).Set(s.Out), Out: new(uint256.Int).Set(s.Out), Height: s.Height, Timestamp: s.Timestamp, Paid: new(uint256.Int), Recommitted: new(uint256.Int), ActionDebits: new(uint256.Int), Forfeited: new(uint256.Int), ParamsHash: s.ParamsHash, ActionTag: s.ActionTag, ActionSalt: s.ActionSalt, Instr: s.Instr}`)
	e["OpenEscrowSlot"].expect(4, `if err := addTotal(st, SlotTotalOut, slot.Out); err != nil { st.RevertToSnapshot(snap) return err }`)
	e["OpenEscrowSlot"].expect(5, `if err := addTotal(st, SlotTotalEscrow, slot.Out); err != nil { st.RevertToSnapshot(snap) return err }`)
	e["OpenEscrowSlot"].expect(6, `writeEscrowSlot(st, marker, nil, slot)`)
	e["openSlotOf"].expect(0, `old, ok := ReadEscrowSlot(st, marker)`)
	e["openSlotOf"].expect(1, `if !ok || old.Policy != policy { return nil, nil, fmt.Errorf("%w: %x", ErrEscrowSlotMissing, marker) }`)
	e["openSlotOf"].expect(2, `if !old.Open { return nil, nil, fmt.Errorf("%w: %x", ErrEscrowSlotClosed, marker) }`)
	e["openSlotOf"].expect(4, `cp.Remaining = new(uint256.Int).Set(old.Remaining)`)
	e["openSlotOf"].expect(5, `cp.Paid = new(uint256.Int).Set(old.Paid)`)
	e["openSlotOf"].expect(6, `cp.Recommitted = new(uint256.Int).Set(old.Recommitted)`)
	e["openSlotOf"].expect(7, `cp.ActionDebits = new(uint256.Int).Set(old.ActionDebits)`)
	e["openSlotOf"].expect(8, `cp.Forfeited = new(uint256.Int).Set(old.Forfeited)`)
	e["take"].expect(0, `if amount == nil || amount.LtUint64(min) || amount.Gt(s.Remaining) { return fmt.Errorf("%w: %v of remaining %v", ErrEscrowAmount, amount, s.Remaining) }`)
	e["take"].expect(1, `s.Remaining.Sub(s.Remaining, amount)`)
	e["take"].expect(2, `counter.Add(counter, amount)`)
	e["closeIfEmpty"].expect(0, `if !s.Remaining.IsZero() { return false }`)
	e["closeIfEmpty"].expect(1, `s.close()`)
	e["close"].expect(0, `s.Open = false`)
	e["close"].expect(1, `s.ParamsHash, s.ActionTag, s.ActionSalt, s.Instr = common.Hash{}, common.Hash{}, common.Hash{}, common.Hash{}`)
	e["finish"].expect(1, `writeEscrowSlot(st, marker, old, s)`)
	e["PayEscrowSlot"].expect(0, `old, s, err := openSlotOf(st, policy, marker)`)
	e["PayEscrowSlot"].expect(3, `if ghost.IsRegisteredPolicy(st, dest) || ghost.IsReservedAddress(dest) { return fmt.Errorf("%w: %v", ErrEscrowDest, dest) }`)
	e["PayEscrowSlot"].expect(4, `if err := subTotal(st, SlotTotalEscrow, amount); err != nil { return err }`)
	e["PayEscrowSlot"].expect(5, `s.closeIfEmpty()`)
	e["PayEscrowSlot"].expect(6, `st.AddBalance(dest, amount)`)
	e["PayEscrowSlot"].expect(8, `finish(st, marker, old, s, height, nil)`)
	e["RecommitEscrowSlot"].expect(0, `old, s, err := openSlotOf(st, policy, marker)`)
	e["RecommitEscrowSlot"].expect(3, `if f == (common.Hash{}) { return ErrCommitZeroF }`)
	e["RecommitEscrowSlot"].expect(4, `snap := st.Snapshot()`)
	e["RecommitEscrowSlot"].expect(5, `if err := subTotal(st, SlotTotalEscrow, amount); err != nil { return err }`)
	e["RecommitEscrowSlot"].expect(6, `if err := appendCommit(st, height, &Commit{F: f, Value: new(uint256.Int).Set(amount), Note: note, Salt: &salt}); err != nil { st.RevertToSnapshot(snap) return err }`)
	e["RecommitEscrowSlot"].expect(7, `s.closeIfEmpty()`)
	e["RecommitEscrowSlot"].expect(9, `finish(st, marker, old, s, height, nil)`)
	e["CloseEscrowSlot"].expect(0, `old, s, err := openSlotOf(st, policy, marker)`)
	e["CloseEscrowSlot"].expect(2, `forfeited := new(uint256.Int).Set(s.Remaining)`)
	e["CloseEscrowSlot"].expect(3, `if err := subTotal(st, SlotTotalEscrow, forfeited); err != nil { return err }`)
	e["CloseEscrowSlot"].expect(4, `s.Forfeited.Add(s.Forfeited, forfeited)`)
	e["CloseEscrowSlot"].expect(5, `s.Remaining.Clear()`)
	e["CloseEscrowSlot"].expect(6, `s.close()`)
	e["CloseEscrowSlot"].expect(7, `finish(st, marker, old, s, height, forfeited)`)
	e["DebitEscrowSlot"].expect(0, `old, s, err := openSlotOf(st, policy, marker)`)
	e["DebitEscrowSlot"].expect(2, `if s.ActionNonce == ^uint64(0) { return fmt.Errorf("%w: %x", ErrEscrowNonce, marker) }`)
	e["DebitEscrowSlot"].expect(4, `s.ActionNonce++`)
	e["DebitEscrowSlot"].expect(5, `if err := subTotal(st, SlotTotalEscrow, debit); err != nil { return err }`)
	e["DebitEscrowSlot"].expect(6, `s.closeIfEmpty()`)
	e["DebitEscrowSlot"].expect(7, `finish(st, marker, old, s, height, nil)`)
	g["addTotal"].expect(2, `sum, overflow := new(uint256.Int).AddOverflow(cur, v)`)
	g["addTotal"].expect(3, `if overflow { return fmt.Errorf("%w: slot %d overflows", ErrTotals, slot) }`)
	g["addTotal"].expect(6, `st.SetState(ghost.PrivTotalsAccount, key, common.Hash(sum.Bytes32()))`)
	g["subTotal"].expect(2, `if v.Gt(cur) { return fmt.Errorf("%w: slot %d below zero", ErrTotals, slot) }`)
	g["subTotal"].expect(3, `st.SetState(ghost.PrivTotalsAccount, key, common.Hash(new(uint256.Int).Sub(cur, v).Bytes32()))`)
	a["CheckAction"].expect(9, `if a.Nonce != slot.ActionNonce { return nil, Fee{}, fmt.Errorf("%w: have %d, slot %d", ErrActionNonce, a.Nonce, slot.ActionNonce) }`)
	a["CheckAction"].expect(10, `if !a.ExpectedRemaining.Eq(slot.Remaining) { return nil, Fee{}, fmt.Errorf("%w: have %v, slot %v", ErrActionRemaining, a.ExpectedRemaining, slot.Remaining) }`)
	a["CheckAction"].expect(16, `if a.Debit.Lt(burn) { return nil, Fee{}, fmt.Errorf("%w: debit %v, G_ACTION times the base fee %v", ErrActionDebit, a.Debit, burn) }`)
	a["CheckAction"].expect(17, `if a.Debit.Gt(slot.Remaining) { return nil, Fee{}, fmt.Errorf("%w: debit %v, remaining %v", ErrActionDebit, a.Debit, slot.Remaining) }`)
	a["CheckAction"].expect(21, `return a, Fee{Price: baseFee, BasePart: new(uint256.Int).Set(burn), Burn: burn, Tip: new(uint256.Int).Sub(a.Debit, burn), Total: new(uint256.Int).Set(a.Debit)}, nil`)
	a["SettleAction"].expect(2, `if fee.Total == nil || fee.Burn == nil || fee.Tip == nil || !new(uint256.Int).Add(fee.Burn, fee.Tip).Eq(fee.Total) || !fee.Total.Eq(a.Debit) { return nil, fmt.Errorf("%w: debit %v not split into burn and tip", ErrActionDebit, a.Debit) }`)
	a["SettleAction"].expect(4, `snap := st.Snapshot()`)
	a["SettleAction"].expect(5, `if err := DebitEscrowSlot(st, height, slot.Policy, a.Marker, a.Debit); err != nil { st.RevertToSnapshot(snap) return nil, fmt.Errorf("%w: %w", ErrActionDebit, err) }`)
	a["SettleAction"].expect(6, `st.AddBalance(env.Header.Coinbase, fee.Tip)`)
	b["ApplyPolicyAction"].expect(5, `a, fee, err := ghostpriv.CheckAction(statedb, env, ghostpriv.ActiveVerifier(), tx.GhostPolicyActionEnvelope())`)
	b["ApplyPolicyAction"].expect(7, `snap := statedb.Snapshot()`)
	b["ApplyPolicyAction"].expect(8, `slot, err := ghostpriv.SettleAction(statedb, env, a, fee)`)
	b["ApplyPolicyAction"].expect(9, `if err != nil { statedb.RevertToSnapshot(snap) gp.AddGas(gas) return nil, err }`)
	b["ApplyPolicyAction"].expect(10, `remaining := ghostpriv.ReadEscrowRemaining(statedb, a.Marker)`)
	b["ApplyPolicyAction"].expect(16, `ret, left, callErr := evm.Call(vm.AccountRef(caller), policy, a.Calldata, ghostpriv.ActionCallGas, new(uint256.Int))`)
	b["ApplyPolicyAction"].expect(19, `if err := evm.TakeUnverifiable(); err != nil { statedb.RevertToSnapshot(snap) gp.AddGas(gas) return nil, err }`)
	b["ApplyPolicyAction"].expect(21, `ghostpriv.WriteActionResult(statedb, header.Number.Uint64(), a, callErr == nil, ghostpriv.ActionCallGas-left, ret)`)
	v["Call"].expect(8, `snapshot := evm.StateDB.Snapshot()`)
	v["Call"].expect(15, `if err != nil { evm.StateDB.RevertToSnapshot(snapshot) if err != ErrExecutionReverted { gas = 0 } }`)
	c["appendCommit"].expect(2, `res, err := ghosttree.AppendTagged(st, ghosttree.Coin, height, leaf, c.Tag)`)
	c["appendCommit"].expect(6, `if err := addTotal(st, SlotTotalIn, c.Value); err != nil { st.RevertToSnapshot(snap) return err }`)
	g["VMax"].expect(0, "new(uint256.Int).Sub(new(uint256.Int).Lsh(uint256.NewInt(1), 96), uint256.NewInt(1))")
	e["EscrowSlotWords"].expect(0, "8")
	e["escrowAccountedWords"].expect(0, "4")
	width := number(e["escrowAmountBytes"][0])
	if width != 12 {
		panic("amount width differs from the opening bound")
	}
	fmt.Printf("-- Generated from the selected node by project.go.\nimport Slot\n\nnamespace Ghost.Escrow\n\ndef amountBound : Nat := 2^%d\ndef nonceBound : Nat := 2^64\n\n", 8*width)
	layout(e, width)
	project(e)
}
