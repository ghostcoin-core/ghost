// Extract the pool guards and the receipt arithmetic on successful calls.
// Digest pins cover the surrounding state transition and handler code.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"strings"
)

func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}

func need(n ast.Node, want string) {
	if got := text(n); got != want {
		panic(fmt.Sprintf("review gas expression %q, wanted %q", got, want))
	}
}

type source map[string][]ast.Stmt

func read(path string) source {
	f, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	out := source{}
	for _, d := range f.Decls {
		if fn, ok := d.(*ast.FuncDecl); ok && fn.Body != nil {
			name := fn.Name.Name
			if _, dup := out[name]; dup {
				panic("ambiguous gas helper " + name)
			}
			out[name] = fn.Body.List
		}
	}
	return out
}

func (s source) body(name string, size int) []ast.Stmt {
	b := s[name]
	if len(b) != size {
		panic("review gas helper " + name)
	}
	return b
}

func guard(b []ast.Stmt, right, exit, write, done string) string {
	test := b[0].(*ast.IfStmt)
	if test.Init != nil || test.Else != nil {
		panic("review pool branching")
	}
	cond := test.Cond.(*ast.BinaryExpr)
	need(cond.X, "uint64(*gp)")
	need(cond.Y, right)
	need(test.Body, exit)
	need(b[1], write)
	need(b[2], done)
	switch cond.Op {
	case token.LSS:
		return "<"
	case token.GTR:
		return ">"
	case token.GEQ:
		return "≥"
	case token.LEQ:
		return "≤"
	default:
		panic("review pool comparison")
	}
}

func native(st []ast.Stmt, debit int) string {
	if debit >= 0 {
		i := debit
		need(st[i], "gas := tx.Gas()")
		need(st[i+1], "if err := gp.SubGas(gas); err != nil { return nil, err }")
	}
	ret := st[len(st)-1].(*ast.ReturnStmt)
	call := ret.Results[0].(*ast.CallExpr)
	need(ret.Results[1], "nil")
	need(call.Fun, "ghostNativeReceipt")
	args := []string{"config", "statedb", "header", "blockHash", "tx", "", "usedGas"}
	if len(call.Args) != len(args) {
		panic("changed native receipt")
	}
	for i, a := range args {
		if a != "" {
			need(call.Args[i], a)
		}
	}
	switch text(call.Args[5]) {
	case "gas":
		if debit >= 0 {
			return "x.limit"
		}
	case "0":
		return "0"
	case "1":
		return "1"
	}
	panic("review native receipt amount")
}

func receipt(b []ast.Stmt, i int) {
	need(b[i], "*usedGas += gas")
	makeReceipt := b[i+1].(*ast.AssignStmt)
	need(makeReceipt.Lhs[0], "receipt")
	fields := makeReceipt.Rhs[0].(*ast.UnaryExpr).X.(*ast.CompositeLit)
	need(fields.Type, "types.Receipt")
	want := map[string]string{"Type": "tx.Type()", "Status": "types.ReceiptStatusSuccessful", "CumulativeGasUsed": "*usedGas", "GasUsed": "gas"}
	for _, field := range fields.Elts {
		kv := field.(*ast.KeyValueExpr)
		name := text(kv.Key)
		if s, ok := want[name]; ok {
			need(kv.Value, s)
			delete(want, name)
		}
	}
	if len(want) != 0 {
		panic("incomplete receipt")
	}
}

func main() {
	pool, processor, transition, action := read(os.Args[1]), read(os.Args[2]), read(os.Args[3]), read(os.Args[4])
	sub := guard(pool.body("SubGas", 3), "amount", "{ return ErrGasLimitReached }", "*(*uint64)(gp) -= amount", "return nil")
	add := guard(pool.body("AddGas", 3), "math.MaxUint64 - amount", `{ panic("gas pool pushed above uint64") }`, "*(*uint64)(gp) += amount", "return gp")
	process := processor.body("Process", 13)
	decl := process[0].(*ast.DeclStmt).Decl.(*ast.GenDecl)
	need(decl.Specs[1], "usedGas = new(uint64)")
	need(decl.Specs[6], "gp = new(GasPool).AddGas(block.GasLimit())")
	need(process[12], "return receipts, allLogs, *usedGas, nil")
	reveal := native(processor.body("applyGhostReveal", 7), 0)
	bundle := native(processor.body("applyGhostBundleWith", 6), 1)
	if reveal != bundle || reveal != "x.limit" {
		panic("fixed charge differs from reserve")
	}
	root := native(processor.body("applyGhostPublicRoot", 7), -1)
	receipt(processor.body("ghostNativeReceipt", 11), 3)
	policy := action.body("ApplyPolicyAction", 33)
	need(policy[1], "gas := tx.Gas()")
	need(policy[3], "if err := gp.SubGas(gas); err != nil { return nil, err }")
	receipt(policy, 25)
	need(processor.body("applyGhostBindingTx", 15)[14], "return applyTransaction(msg, config, gp, statedb, header.Number, blockHash, tx, usedGas, evm)")
	buy := transition.body("buyGas", 14)
	need(buy[8], "if err := st.gp.SubGas(st.msg.GasLimit); err != nil { return err }")
	need(buy[10], "st.initialGas = st.msg.GasLimit")
	need(transition.body("refundGas", 8)[6], "st.gp.AddGas(st.gasRemaining)")
	need(transition.body("gasUsed", 1)[0], "return st.initialGas - st.gasRemaining")
	need(transition.body("TransitionDb", 22)[21], "return &ExecutionResult{UsedGas: st.gasUsed(), RefundedGas: gasRefund, Err: vmerr, ReturnData: ret}, nil")
	tx := processor.body("applyTransaction", 20)
	need(tx[7], "*usedGas += result.UsedGas")
	need(tx[8], "receipt := &types.Receipt{Type: tx.Type(), PostState: root, CumulativeGasUsed: *usedGas}")
	need(tx[9], "if result.Failed() { receipt.Status = types.ReceiptStatusFailed } else { receipt.Status = types.ReceiptStatusSuccessful }")
	need(tx[11], "receipt.GasUsed = result.UsedGas")
	fmt.Printf(`-- Generated from the selected Go AST by project.go.
import BlockGasSpec

namespace Ghost.BlockGas
open Ghost.TxGate

def nodeReserve (pool amount : Nat) : Option Nat :=
  if pool %s amount then none else some (pool - amount)

def nodeReturn (pool amount : Nat) : Option Nat :=
  if pool %s cap - 1 - amount then none else some (pool + amount)

def nodeCost (x : Input) (h : ProcessorHandler) : Cost :=
  match h with
  | .accountMsg | .binding => ⟨x.limit, x.returned, !x.reverted⟩
  | .reveal | .bundle | .policyAction => ⟨%s, 0, true⟩
  | .publicRoot => ⟨%s, 0, true⟩

def nodeReceipt (kind used : Nat) (c : Cost) : Receipt :=
  ⟨kind, c.success, c.net, (used + c.net) %% cap⟩

end Ghost.BlockGas
`, sub, add, reveal, root)
}
