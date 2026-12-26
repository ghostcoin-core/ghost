// Project the active non-blob path of the ordinary account transition.
// The node digests and the ordered checks delimit the translated Go subset.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
)

var files = token.NewFileSet()
var functions = map[string]*ast.BlockStmt{}
var constants = map[string]ast.Expr{}

func read(name string) {
	f, err := parser.ParseFile(files, filepath.Join(os.Args[1], name), nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	for _, d := range f.Decls {
		switch n := d.(type) {
		case *ast.FuncDecl:
			functions[n.Name.Name] = n.Body
		case *ast.GenDecl:
			if n.Tok != token.CONST && n.Tok != token.VAR {
				continue
			}
			for _, spec := range n.Specs {
				v := spec.(*ast.ValueSpec)
				if len(v.Names) == 1 && len(v.Values) == 1 {
					constants[v.Names[0].Name] = v.Values[0]
				}
			}
		}
	}
}

func spell(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, files, n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func ordered(name string, steps ...string) {
	s := spell(functions[name])
	for _, step := range steps {
		_, rest, ok := strings.Cut(s, step)
		if !ok {
			panic("missing ordered operation in " + name + " " + step)
		}
		s = rest
	}
}

func rhs(stmt ast.Stmt, lhs string, op token.Token) ast.Expr {
	a := stmt.(*ast.AssignStmt)
	if len(a.Lhs) != 1 || len(a.Rhs) != 1 || spell(a.Lhs[0]) != lhs || a.Tok != op {
		panic("unexpected assignment " + spell(a))
	}
	return a.Rhs[0]
}

func arm(stmt ast.Stmt) []ast.Stmt       { return stmt.(*ast.IfStmt).Body.List }
func otherwise(stmt ast.Stmt) []ast.Stmt { return stmt.(*ast.IfStmt).Else.(*ast.BlockStmt).List }

var operators = map[token.Token]string{
	token.ADD: "+", token.SUB: "-", token.QUO: "/", token.MUL: "*",
	token.LSS: "<", token.GTR: ">", token.GEQ: "≥", token.LEQ: "≤",
}

// Bindings carry the successive values of the mutable big integers.
type bindings map[string]string

func (b bindings) expr(e ast.Expr) string {
	if name := b[spell(e)]; name != "" {
		return name
	}
	switch n := e.(type) {
	case *ast.BasicLit:
		if n.Kind == token.INT {
			return n.Value
		}
	case *ast.BinaryExpr:
		op := operators[n.Op]
		if op == "" {
			break
		}
		if c, ok := n.X.(*ast.CallExpr); ok && strings.HasSuffix(spell(c.Fun), ".Cmp") && spell(n.Y) == "0" {
			return b.expr(c.Fun.(*ast.SelectorExpr).X) + " " + op + " " + b.expr(c.Args[0])
		}
		return "(" + b.expr(n.X) + " " + op + " " + b.expr(n.Y) + ")"
	case *ast.CallExpr:
		switch spell(n.Fun) {
		case "new(big.Int).SetUint64", "balanceCheck.SetUint64", "uint256.MustFromBig", "uint256.NewInt", "new(uint256.Int).SetUint64":
			return b.expr(n.Args[0])
		case "cmath.BigMin":
			return "min " + b.expr(n.Args[0]) + " " + b.expr(n.Args[1])
		case "msg.GasPrice.Add", "balanceCheck.Add":
			return "(" + b.expr(n.Args[0]) + " + " + b.expr(n.Args[1]) + ")"
		case "new(big.Int).Sub":
			return "(" + b.expr(n.Args[0]) + " - " + b.expr(n.Args[1]) + ")"
		case "mgval.Mul", "balanceCheck.Mul", "remaining.Mul", "fee.Mul":
			return "(" + b.expr(n.Args[0]) + " * " + b.expr(n.Args[1]) + ")"
		}
	}
	panic("unsupported expression " + spell(e))
}

// For nonnegative fee fields bit length greater than k means at least 2^k.
func (b bindings) wide(stmt ast.Stmt) string {
	test := stmt.(*ast.IfStmt)
	size := rhs(test.Init, "l", token.DEFINE).(*ast.CallExpr).Fun.(*ast.SelectorExpr)
	cmp := test.Cond.(*ast.BinaryExpr)
	if size.Sel.Name != "BitLen" || spell(cmp.X) != "l" || cmp.Op != token.GTR {
		panic("unexpected field width")
	}
	return b.expr(size.X) + " ≥ 2^" + b.expr(cmp.Y)
}

func main() {
	for _, path := range []string{"core/state_transition.go", "core/gaspool.go", "core/evm.go",
		"core/state_processor.go", "core/vm/evm.go", "params/vars/protocol_params.go", "common/math/big.go"} {
		read(path)
	}
	ordered("BigMin", "x.Cmp(y) > 0", "return y", "return x")
	ordered("TransactionToMessage", "GasFeeCap: new(big.Int).Set(tx.GasFeeCap())",
		"GasTipCap: new(big.Int).Set(tx.GasTipCap())", "SkipAccountChecks: false", "if baseFee != nil", "types.CheckTxType(tx)")
	ordered("preCheck", "GetEIP1559Transition", "skipCheck := st.evm.Config.NoBaseFee &&", "if !skipCheck",
		"ErrFeeCapVeryHigh", "ErrTipVeryHigh", "ErrTipAboveFeeCap", "ErrFeeCapTooLow", "return st.buyGas()")
	ordered("buyGas", "if st.msg.GasFeeCap != nil", "if blobGas := st.blobGasUsed(); blobGas > 0",
		"balanceCheckU256, overflow := uint256.FromBig(balanceCheck)", "if overflow", "ErrInsufficientFunds",
		"have, want := st.state.GetBalance(st.msg.From), balanceCheckU256", "ErrInsufficientFunds",
		"if err := st.gp.SubGas(st.msg.GasLimit); err != nil { return err }",
		"mgvalU256, _ := uint256.FromBig(mgval)", "st.state.SubBalance(st.msg.From, mgvalU256)")
	ordered("SubGas", "return ErrGasLimitReached", "*(*uint64)(gp) -= amount", "return nil")
	ordered("AddGas", "if uint64(*gp) > math.MaxUint64-amount", "panic(", "*(*uint64)(gp) += amount")
	ordered("TransitionDb", "st.preCheck()", "GetEIP1559Transition", "GetEIP3529Transition",
		"msg.intrinsicGas(", "if st.gasRemaining < gas", "ErrIntrinsicGas", "st.gasRemaining -= gas",
		"st.state.SetNonce(msg.From, st.state.GetNonce(sender.Address())+1)",
		"ret, st.gasRemaining, vmerr = st.evm.Call(", "st.evm.TakeUnverifiable()",
		"st.gp.AddGas(st.initialGas)", "return nil, err", "if !eip3529f", "if eip1559f",
		"effectiveTipU256, _ := uint256.FromBig(effectiveTip)", "if st.evm.Config.NoBaseFee &&",
		"st.state.AddBalance(st.evm.Context.Coinbase, fee)",
		"UsedGas: st.gasUsed()", "RefundedGas: gasRefund", "Err: vmerr")
	ordered("Call", "snapshot := evm.StateDB.Snapshot()", "evm.Context.Transfer(evm.StateDB, caller.Address(), addr, value)",
		"gas = contract.Gas", "if err != nil", "evm.StateDB.RevertToSnapshot(snapshot)",
		"if err != ErrExecutionReverted { gas = 0 }")
	ordered("Transfer", "db.SubBalance(sender, amount)", "db.AddBalance(recipient, amount)")
	ordered("refundGas", "st.state.AddBalance(st.msg.From, remaining)", "st.gp.AddGas(st.gasRemaining)", "return refund")
	ordered("applyTransaction", "ApplyMessage(evm, msg, gp)", "if err != nil { return nil, err }",
		"*usedGas += result.UsedGas", "CumulativeGasUsed: *usedGas", "result.Failed()",
		"types.ReceiptStatusFailed", "types.ReceiptStatusSuccessful", "receipt.GasUsed = result.UsedGas")

	b := bindings{
		"msg.GasFeeCap": "o.cap", "st.msg.GasFeeCap": "o.cap", "st.msg.GasLimit": "o.limit",
		"st.msg.GasPrice": "price o", "msg.GasTipCap": "o.tip", "baseFee": "o.base",
		"st.evm.Context.BaseFee": "o.base", "st.msg.Value": "o.value",
		"have": "balance", "want": "required o", "uint64(*gp)": "pool", "amount": "o.limit",
		"st.initialGas": "initial", "st.gasRemaining": "left", "refund": "amount",
		"st.state.GetRefund()": "u.counter", "refundQuotient": "quotient", "st.gasUsed()": "gross o u",
	}
	message := functions["TransactionToMessage"].List
	price := b.expr(rhs(arm(message[1])[0], "msg.GasPrice", token.ASSIGN))
	checks := arm(arm(functions["preCheck"].List[2])[1])
	buy := functions["buyGas"].List
	b["mgval"] = b.expr(rhs(buy[0], "mgval", token.DEFINE))
	prepay := b.expr(rhs(buy[1], "mgval", token.ASSIGN))
	check := arm(buy[3])
	b["balanceCheck"] = b.expr(check[0].(*ast.ExprStmt).X)
	b["balanceCheck"] = b.expr(rhs(check[1], "balanceCheck", token.ASSIGN))
	required := b.expr(check[2].(*ast.ExprStmt).X)
	gas := b.expr(functions["gasUsed"].List[0].(*ast.ReturnStmt).Results[0])
	transition := functions["TransitionDb"].List
	quotientCall := rhs(otherwise(transition[16])[0], "gasRefund", token.ASSIGN).(*ast.CallExpr)
	if spell(quotientCall.Fun) != "st.refundGas" {
		panic("missing refund")
	}
	quotient := b.expr(constants[quotientCall.Args[0].(*ast.SelectorExpr).Sel.Name])
	tip := b.expr(rhs(arm(transition[18])[0], "effectiveTip", token.ASSIGN))
	refund := functions["refundGas"].List
	cap := b.expr(rhs(refund[0], "refund", token.DEFINE))
	condition := b.expr(refund[1].(*ast.IfStmt).Cond)
	clipped := b.expr(rhs(arm(refund[1])[0], "refund", token.ASSIGN))
	b["refund"] = "refund o u"
	increment := b.expr(rhs(refund[2], "st.gasRemaining", token.ADD_ASSIGN))
	b["st.gasRemaining"] = "remaining o u"
	b["remaining"] = b.expr(rhs(refund[3], "remaining", token.DEFINE))
	returned := b.expr(rhs(refund[4], "remaining", token.ASSIGN))
	payment := otherwise(transition[20])
	b["st.gasUsed()"], b["effectiveTipU256"] = "charged o u", "effectiveTip o"
	b["fee"] = b.expr(rhs(payment[0], "fee", token.DEFINE))
	reward := b.expr(payment[1].(*ast.ExprStmt).X)

	fmt.Printf(`-- Generated by project.go for ordinary non-blob account messages.
import GasTerms

namespace Ghost.GasFees

def quotient : Nat := %s
def price (o : Offer) : Nat := %s
def effectiveTip (o : Offer) : Nat := %s
def prepay (o : Offer) : Nat := %s
def required (o : Offer) : Nat := %s

def gate (o : Offer) (balance pool : Nat) : Gate :=
  if %s then .feeWide
  else if %s then .tipWide
  else if %s then .tipAbove
  else if %s then .belowBase
  else if required o ≥ 2^256 then .overflow
  else if %s then .funds
  else if %s then .blockGas
  else .ok

def buy (o : Offer) (balance pool : Nat) : Purchase :=
  let status := gate o balance pool
  if status = .ok then
    ⟨status, balance - prepay o, pool - o.limit, %s, %s⟩
  else { status, balance, pool }

def gasUsed (initial left : Nat) : Nat := %s
def gross (o : Offer) (u : Usage) := gasUsed o.limit u.left

def refund (o : Offer) (u : Usage) : Nat :=
  let amount := %s
  if %s then %s else amount

def remaining (o : Offer) (u : Usage) := u.left + %s
def returnValue (o : Offer) (u : Usage) := %s
def returnGas (o : Offer) (u : Usage) (pool : Nat) := pool + remaining o u
def charged (o : Offer) (u : Usage) := gasUsed o.limit (remaining o u)
def reward (o : Offer) (u : Usage) := %s

end Ghost.GasFees
`, quotient, price, tip, prepay, required, b.wide(checks[0]), b.wide(checks[1]),
		b.expr(checks[2].(*ast.IfStmt).Cond), b.expr(checks[3].(*ast.IfStmt).Cond),
		b.expr(buy[7].(*ast.IfStmt).Cond), b.expr(functions["SubGas"].List[0].(*ast.IfStmt).Cond),
		b.expr(rhs(buy[10], "st.initialGas", token.ASSIGN)), b.expr(rhs(buy[9], "st.gasRemaining", token.ADD_ASSIGN)),
		gas, cap, condition, clipped, increment, returned, reward)
}
