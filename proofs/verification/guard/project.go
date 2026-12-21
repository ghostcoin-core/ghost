// Emit the frozen program and check its interface to the native calls.
// The Lean assembler must produce the same bytes and entry positions.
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
		panic("review Guard mapping for " + name)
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
func main() {
	guard := read("params/ghost/guard.go", "7ba4e1c27e7e18059d1dc2759a402a7f0f339db5c3600e13833b1e0a249f1573")
	native := read("core/vm/escrow_natives.go", "0daa30555b7fe2dd08cef6d22c1511f87d4a7a2702ad4daf06343c90c64f6669")
	policy := read("core/policy_action.go", "87d95adc01702ff17a541ec43287cf3a0fd976aaa2ec2665911306375e4dc154")
	native["remainingWord"].expect(0, `return amountWordOf(ghostpriv.ReadEscrowRemaining(evm.StateDB, marker))`)
	native["EscrowSlotWords"].expect(0, `out := make([]byte, 0, EscrowSlotWordCount*32)`)
	native["EscrowSlotWords"].expect(1, `open := uint64(0)`)
	native["EscrowSlotWords"].expect(2, `if s.Open { open = 1 }`)
	native["EscrowSlotWords"].expect(3, `out = append(out, common.LeftPadBytes(s.Policy[:], 32)...)`)
	native["EscrowSlotWords"].expect(4, `out = append(out, uintWord(open)...)`)
	native["EscrowSlotWords"].expect(5, `out = append(out, uintWord(s.ActionNonce)...)`)
	native["EscrowSlotWords"].expect(6, `out = append(out, amountWordOf(s.Remaining)...)`)
	native["EscrowSlotWords"].expect(7, `out = append(out, amountWordOf(s.Out)...)`)
	native["EscrowSlotWords"].expect(8, `out = append(out, uintWord(s.Height)...)`)
	native["EscrowSlotWords"].expect(9, `out = append(out, uintWord(s.Timestamp)...)`)
	native["EscrowSlotWords"].expect(10, `out = append(out, amountWordOf(s.Paid)...)`)
	native["EscrowSlotWords"].expect(11, `out = append(out, amountWordOf(s.Recommitted)...)`)
	native["EscrowSlotWords"].expect(12, `out = append(out, amountWordOf(s.ActionDebits)...)`)
	native["EscrowSlotWords"].expect(13, `out = append(out, amountWordOf(s.Forfeited)...)`)
	native["EscrowSlotWords"].expect(14, `out = append(out, s.ParamsHash[:]...)`)
	native["EscrowSlotWords"].expect(15, `out = append(out, s.ActionTag[:]...)`)
	native["EscrowSlotWords"].expect(16, `out = append(out, s.ActionSalt[:]...)`)
	native["EscrowSlotWords"].expect(17, `out = append(out, s.Instr[:]...)`)
	native["EscrowSlotWords"].expect(18, `return out`)
	native["actionOf"].expect(0, `if len(input) != 4 { return nil, errEscrowInput }`)
	native["actionOf"].expect(1, `if evm.action == nil { return nil, errNoAction }`)
	native["actionOf"].expect(2, `if evm.action.Policy != self { return nil, errEscrowCaller }`)
	native["actionOf"].expect(3, `return evm.action, nil`)
	native["runEscrowNative"].expect(0, `if len(input) < 4 { return nil, errEscrowInput }`)
	native["runEscrowNative"].expect(1, `self, ok := frozenCaller(caller)`)
	native["runEscrowNative"].expect(2, `if !ok { return nil, errEscrowCaller }`)
	native["runEscrowNative"].expect(3, `height := evm.Context.BlockNumber.Uint64()`)
	native["runEscrowNative"].expect(4, `args := input[4:]`)
	native["runEscrowNative"].expect(5, `switch [4]byte(input[:4]) { case EscrowSlotSelector: if len(input) != escrowMarkerInputSize { return nil, errEscrowInput } marker := common.BytesToHash(args) slot, ok := ghostpriv.ReadEscrowSlot(evm.StateDB, marker) if !ok || slot.Policy != self { return nil, errEscrowCaller } return EscrowSlotWords(slot), nil case EscrowPaySelector: if len(input) != escrowPayInputSize { return nil, errEscrowInput } if static { return nil, errEscrowStatic } marker := common.BytesToHash(args[:32]) dest, ok := addressWord(args[32:64]) if !ok { return nil, errEscrowInput } amount, ok := amountArg(args[64:96]) if !ok { return nil, errEscrowInput } if err := ghostpriv.PayEscrowSlot(evm.StateDB, height, self, marker, dest, amount); err != nil { return nil, err } return evm.remainingWord(marker), nil case EscrowRecommitSelector: if static { return nil, errEscrowStatic } marker, f, salt, amount, note, err := decodeRecommit(args) if err != nil { return nil, err } if err := ghostpriv.RecommitEscrowSlot(evm.StateDB, height, self, marker, f, salt, amount, note); err != nil { return nil, err } return evm.remainingWord(marker), nil case EscrowCloseSelector: if len(input) != escrowMarkerInputSize { return nil, errEscrowInput } if static { return nil, errEscrowStatic } marker := common.BytesToHash(args) if err := ghostpriv.CloseEscrowSlot(evm.StateDB, height, self, marker); err != nil { return nil, err } return evm.remainingWord(marker), nil case ActionMarkerSelector: a, err := evm.actionOf(self, input) if err != nil { return nil, err } return common.CopyBytes(a.Marker[:]), nil case ActionSettleSelector: a, err := evm.actionOf(self, input) if err != nil { return nil, err } out := make([]byte, 0, 64) out = append(out, amountWordOf(a.Debit)...) out = append(out, amountWordOf(a.Remaining)...) return out, nil }`)
	native["runEscrowNative"].expect(6, `return nil, errEscrowInput`)
	native["decodeRecommit"].expect(0, `const head = escrowRecommitHeadWords * 32`)
	native["decodeRecommit"].expect(1, `if len(args) < head+32 { err = errEscrowInput return }`)
	native["decodeRecommit"].expect(2, `marker = common.BytesToHash(args[0:32])`)
	native["decodeRecommit"].expect(3, `f = common.BytesToHash(args[32:64])`)
	native["decodeRecommit"].expect(4, `if !isZeroBytes(args[64+ghostpriv.SaltSize : 96]) { err = errEscrowInput return }`)
	native["decodeRecommit"].expect(5, `copy(salt[:], args[64:64+ghostpriv.SaltSize])`)
	native["decodeRecommit"].expect(6, `var ok bool`)
	native["decodeRecommit"].expect(7, `if amount, ok = amountArg(args[96:128]); !ok { err = errEscrowInput return }`)
	native["decodeRecommit"].expect(8, `offset := new(uint256.Int).SetBytes(args[128:160])`)
	native["decodeRecommit"].expect(9, `if !offset.IsUint64() || offset.Uint64() != head { err = errEscrowInput return }`)
	native["decodeRecommit"].expect(10, `length := new(uint256.Int).SetBytes(args[head : head+32])`)
	native["decodeRecommit"].expect(11, `if !length.IsUint64() || length.Uint64() != ghostpriv.NoteSize || len(args)+4 != escrowRecommitInputSize { err = errEscrowInput return }`)
	native["decodeRecommit"].expect(12, `body := args[head+32:]`)
	native["decodeRecommit"].expect(13, `if !isZeroBytes(body[ghostpriv.NoteSize:]) { err = errEscrowInput return }`)
	native["decodeRecommit"].expect(14, `copy(note[:], body[:ghostpriv.NoteSize])`)
	native["decodeRecommit"].expect(15, `return`)
	policy["ApplyPolicyAction"].expect(5, `a, fee, err := ghostpriv.CheckAction(statedb, env, ghostpriv.ActiveVerifier(), tx.GhostPolicyActionEnvelope())`)
	policy["ApplyPolicyAction"].expect(6, `if err != nil { gp.AddGas(gas) return nil, err }`)
	policy["ApplyPolicyAction"].expect(7, `snap := statedb.Snapshot()`)
	policy["ApplyPolicyAction"].expect(8, `slot, err := ghostpriv.SettleAction(statedb, env, a, fee)`)
	policy["ApplyPolicyAction"].expect(9, `if err != nil { statedb.RevertToSnapshot(snap) gp.AddGas(gas) return nil, err }`)
	policy["ApplyPolicyAction"].expect(10, `remaining := ghostpriv.ReadEscrowRemaining(statedb, a.Marker)`)
	policy["ApplyPolicyAction"].expect(12, `evm.SetActionContext(&vm.ActionContext{Marker: a.Marker, Policy: policy, Debit: new(uint256.Int).Set(a.Debit), Remaining: remaining})`)
	policy["ApplyPolicyAction"].expect(16, `ret, left, callErr := evm.Call(vm.AccountRef(caller), policy, a.Calldata, ghostpriv.ActionCallGas, new(uint256.Int))`)
	policy["ApplyPolicyAction"].expect(18, `evm.SetActionContext(nil)`)
	policy["ApplyPolicyAction"].expect(19, `if err := evm.TakeUnverifiable(); err != nil { statedb.RevertToSnapshot(snap) gp.AddGas(gas) return nil, err }`)
	policy["ApplyPolicyAction"].expect(21, `ghostpriv.WriteActionResult(statedb, header.Number.Uint64(), a, callErr == nil, ghostpriv.ActionCallGas-left, ret)`)
	guard["GuardHoldBlocks"].expect(0, "8_640")
	guard["GuardHoldSeconds"].expect(0, "259_200")
	native["EscrowSlotWordCount"].expect(0, "15")
	native["escrowRecommitHeadWords"].expect(0, "5")
	src, err := os.ReadFile("client/src/guard.rs")
	if err != nil {
		panic(err)
	}
	for _, s := range []string{
		"pub const HOLD_BLOCKS: u64 = 8_640;",
		"pub const HOLD_SECONDS: u64 = 259_200;",
		"let blocks_over = slot.height.checked_add(HOLD_BLOCKS).is_some_and(|end| head.height >= end);",
		"let seconds_over = slot.timestamp.checked_add(HOLD_SECONDS).is_some_and(|end| head.timestamp >= end);",
		"if !(blocks_over && seconds_over) {",
	} {
		if strings.Count(string(src), s) != 1 {
			panic("review client condition " + s)
		}
	}
	expr, err := parser.ParseExpr(guard["GuardRuntimeCode"][0])
	if err != nil {
		panic(err)
	}
	code := expr.(*ast.CompositeLit)
	if show(code.Type) != "[]byte" {
		panic("review program type")
	}
	fmt.Print("import Std\n\n/- Generated from the pinned runtime. -/\nnamespace Ghost.Guard\n\ndef runtime : List Nat := [\n")
	for i, it := range code.Elts {
		v, err := strconv.ParseUint(it.(*ast.BasicLit).Value, 0, 8)
		if err != nil {
			panic(err)
		}
		if i%16 == 0 {
			if i > 0 {
				fmt.Print(",\n")
			}
			fmt.Print("  ")
		} else {
			fmt.Print(", ")
		}
		fmt.Print(v)
	}
	fmt.Print("]\n\nend Ghost.Guard\n")
}
