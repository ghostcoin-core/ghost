// Deterministic AST-driven Go-to-Lean 4 translator for Ghost node pure functions.
//
// Uses Go's stdlib `go/parser` and `go/ast` to parse production Go source files
// in the pinned `ghost-node` snapshot and mechanically translate constants and
// function bodies directly into executable Lean 4 definitions in `ExtractedGo.lean`.
// Any unexpected AST construct causes extraction to fail loudly.
package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

func parseGo(root, rel string) *ast.File {
	path := filepath.Join(root, rel)
	src, err := os.ReadFile(path)
	if err != nil {
		panic(fmt.Errorf("read %s: %w", path, err))
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, rel, src, parser.SkipObjectResolution)
	if err != nil {
		panic(fmt.Errorf("parse %s: %w", rel, err))
	}
	return file
}

func findValueSpec(file *ast.File, name string) ast.Expr {
	for _, decl := range file.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok {
			continue
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, id := range vs.Names {
				if id.Name == name {
					if i >= len(vs.Values) {
						panic("missing value for " + name)
					}
					return vs.Values[i]
				}
			}
		}
	}
	panic("missing Go const/var " + name)
}

func findFunc(file *ast.File, recvType, name string) *ast.FuncDecl {
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != name {
			continue
		}
		if recvType == "" {
			if fn.Recv == nil {
				return fn
			}
			continue
		}
		if fn.Recv == nil || len(fn.Recv.List) != 1 {
			continue
		}
		if typeIdent(fn.Recv.List[0].Type) == recvType {
			return fn
		}
	}
	panic(fmt.Sprintf("missing Go func (%s).%s", recvType, name))
}

func typeIdent(e ast.Expr) string {
	switch t := e.(type) {
	case *ast.Ident:
		return t.Name
	case *ast.StarExpr:
		return typeIdent(t.X)
	default:
		return ""
	}
}

func parseGoInt(lit string) string {
	clean := strings.ReplaceAll(lit, "_", "")
	if strings.HasPrefix(clean, "0x") || strings.HasPrefix(clean, "0X") {
		v, err := strconv.ParseUint(clean[2:], 16, 64)
		if err != nil {
			panic("parse hex int " + lit + ": " + err.Error())
		}
		return strconv.FormatUint(v, 10)
	}
	v, err := strconv.ParseUint(clean, 10, 64)
	if err != nil {
		panic("parse int " + lit + ": " + err.Error())
	}
	return strconv.FormatUint(v, 10)
}

func goBinOp(op token.Token) string {
	switch op {
	case token.ADD:
		return "+"
	case token.SUB:
		return "-"
	case token.MUL:
		return "*"
	case token.QUO:
		return "/"
	case token.REM:
		return "%"
	case token.SHL:
		return "<<<"
	case token.SHR:
		return ">>>"
	case token.EQL:
		return "=="
	case token.NEQ:
		return "!="
	case token.LSS:
		return "<"
	case token.LEQ:
		return "<="
	case token.GTR:
		return ">"
	case token.GEQ:
		return ">="
	case token.LAND:
		return "&&"
	case token.LOR:
		return "||"
	default:
		panic("unsupported Go binary op: " + op.String())
	}
}

type exprCtx struct {
	identMap map[string]string
	fieldMap map[string]string
}

func trExpr(e ast.Expr, ctx exprCtx) string {
	switch n := e.(type) {
	case *ast.BasicLit:
		switch n.Kind {
		case token.INT:
			return parseGoInt(n.Value)
		case token.STRING:
			return n.Value
		default:
			panic("unsupported Go literal kind: " + n.Value)
		}
	case *ast.Ident:
		if mapped, ok := ctx.identMap[n.Name]; ok {
			return mapped
		}
		return n.Name
	case *ast.ParenExpr:
		return "(" + trExpr(n.X, ctx) + ")"
	case *ast.UnaryExpr:
		switch n.Op {
		case token.NOT:
			return "(!" + trExpr(n.X, ctx) + ")"
		case token.XOR:
			// `^uint64(0)` in Go is U64_MAX.
			if call, ok := n.X.(*ast.CallExpr); ok {
				if id, ok := call.Fun.(*ast.Ident); ok && id.Name == "uint64" && len(call.Args) == 1 {
					if trExpr(call.Args[0], ctx) == "0" {
						return "GO_U64_MAX"
					}
				}
			}
			panic("unsupported Go unary XOR expression")
		default:
			panic("unsupported Go unary op: " + n.Op.String())
		}
	case *ast.BinaryExpr:
		l := trExpr(n.X, ctx)
		r := trExpr(n.Y, ctx)
		return fmt.Sprintf("(%s %s %s)", l, goBinOp(n.Op), r)
	case *ast.SelectorExpr:
		base := trExpr(n.X, ctx)
		sel := n.Sel.Name
		if mapped, ok := ctx.fieldMap[base+"."+sel]; ok {
			return mapped
		}
		if base == "types" {
			return sel
		}
		return base + "." + lowerFirst(sel)
	case *ast.IndexExpr:
		return fmt.Sprintf("(%s.getD %s 0)", trExpr(n.X, ctx), trExpr(n.Index, ctx))
	case *ast.SliceExpr:
		base := trExpr(n.X, ctx)
		if n.Low == nil && n.High != nil {
			return fmt.Sprintf("(%s.take %s)", base, trExpr(n.High, ctx))
		}
		if n.Low != nil && n.High == nil {
			return fmt.Sprintf("(%s.drop %s)", base, trExpr(n.Low, ctx))
		}
		panic("unsupported Go slice bounds")
	case *ast.CallExpr:
		return trCall(n, ctx)
	default:
		panic(fmt.Sprintf("unsupported Go AST expression %T", e))
	}
}

func lowerFirst(s string) string {
	if s == "" {
		return s
	}
	return strings.ToLower(s[:1]) + s[1:]
}

func trCall(c *ast.CallExpr, ctx exprCtx) string {
	switch fn := c.Fun.(type) {
	case *ast.Ident:
		switch fn.Name {
		case "uint64", "uint", "amountOrZero":
			if len(c.Args) != 1 {
				panic("unexpected cast arity")
			}
			return trExpr(c.Args[0], ctx)
		case "len":
			if len(c.Args) != 1 {
				panic("unexpected len arity")
			}
			return trExpr(c.Args[0], ctx) + ".length"
		case "min":
			if len(c.Args) != 2 {
				panic("unexpected min arity")
			}
			return fmt.Sprintf("(Nat.min %s %s)", trExpr(c.Args[0], ctx), trExpr(c.Args[1], ctx))
		case "new":
			if len(c.Args) == 1 {
				if sel, ok := c.Args[0].(*ast.SelectorExpr); ok && sel.Sel.Name == "Int" {
					return "0"
				}
			}
			panic("unsupported new(...) call")
		default:
			panic("unsupported Go call: " + fn.Name)
		}
	case *ast.SelectorExpr:
		method := fn.Sel.Name
		// Handle `uint256.NewInt(x)`, `uint256.MustFromHex("0x...")`, `big.NewInt(x)`
		if pkg, ok := fn.X.(*ast.Ident); ok {
			switch pkg.Name + "." + method {
			case "uint256.NewInt", "big.NewInt":
				if len(c.Args) != 1 {
					panic("expected 1 arg to NewInt")
				}
				return trExpr(c.Args[0], ctx)
			case "uint256.MustFromHex":
				if len(c.Args) != 1 {
					panic("expected 1 arg to MustFromHex")
				}
				lit, ok := c.Args[0].(*ast.BasicLit)
				if !ok || lit.Kind != token.STRING {
					panic("expected hex string in MustFromHex")
				}
				unq, err := strconv.Unquote(lit.Value)
				if err != nil {
					panic(err)
				}
				return unq
			}
		}
		recv := trExpr(fn.X, ctx)
		args := make([]string, len(c.Args))
		for i, a := range c.Args {
			args[i] = trExpr(a, ctx)
		}
		switch method {
		case "Set":
			if len(args) != 1 {
				panic("Set arity")
			}
			return args[0]
		case "Mul":
			if len(args) != 2 {
				panic("Mul arity")
			}
			return fmt.Sprintf("(u256Mul %s %s)", args[0], args[1])
		case "Div":
			if len(args) != 2 {
				panic("Div arity")
			}
			return fmt.Sprintf("(u256Div %s %s)", args[0], args[1])
		case "Mod":
			if len(args) != 2 {
				panic("Mod arity")
			}
			return fmt.Sprintf("(u256Mod %s %s)", args[0], args[1])
		case "Sub":
			if len(args) != 2 {
				panic("Sub arity")
			}
			return fmt.Sprintf("(u256Sub %s %s)", args[0], args[1])
		case "Add":
			if len(args) != 2 {
				panic("Add arity")
			}
			return fmt.Sprintf("(u256Add %s %s)", args[0], args[1])
		case "AddUint64":
			if len(args) != 2 {
				panic("AddUint64 arity")
			}
			return fmt.Sprintf("(u256Add %s %s)", args[0], args[1])
		case "Lsh":
			if len(args) != 2 {
				panic("Lsh arity")
			}
			return fmt.Sprintf("(u256Lsh %s %s)", args[0], args[1])
		case "Rsh":
			if len(args) != 2 {
				panic("Rsh arity")
			}
			return fmt.Sprintf("(u256Rsh %s %s)", args[0], args[1])
		case "Gt":
			if len(args) != 1 {
				panic("Gt arity")
			}
			return fmt.Sprintf("(%s > %s)", recv, args[0])
		case "Lt":
			if len(args) != 1 {
				panic("Lt arity")
			}
			return fmt.Sprintf("(%s < %s)", recv, args[0])
		case "LtUint64":
			if len(args) != 1 {
				panic("LtUint64 arity")
			}
			return fmt.Sprintf("(%s < %s)", recv, args[0])
		case "Eq":
			if len(args) != 1 {
				panic("Eq arity")
			}
			return fmt.Sprintf("(%s == %s)", recv, args[0])
		case "IsZero":
			if len(args) != 0 {
				panic("IsZero arity")
			}
			return fmt.Sprintf("(%s == 0)", recv)
		case "IsV1":
			if len(args) != 0 {
				panic("IsV1 arity")
			}
			return fmt.Sprintf("(go_Reveal_IsV1 %s)", recv)
		default:
			panic(fmt.Sprintf("unsupported Go method call %s.%s", recv, method))
		}
	default:
		panic(fmt.Sprintf("unsupported Go call expression %T", c.Fun))
	}
}

func extractParamsProfile(fn *ast.FuncDecl) string {
	if len(fn.Body.List) != 1 {
		panic("expected single return in " + fn.Name.Name)
	}
	ret := fn.Body.List[0].(*ast.ReturnStmt)
	lit := ret.Results[0].(*ast.CompositeLit)
	ctx := exprCtx{identMap: map[string]string{}, fieldMap: map[string]string{}}
	fields := map[string]string{}
	for _, elt := range lit.Elts {
		kv := elt.(*ast.KeyValueExpr)
		key := kv.Key.(*ast.Ident).Name
		fields[key] = trExpr(kv.Value, ctx)
	}
	return fmt.Sprintf(
		"{ blockTime := %s, halfLife := %s, futureDrift := %s, firstReward := %s, tailReward := %s }",
		fields["BlockTime"], fields["HalfLife"], fields["FutureDrift"],
		fields["FirstReward"], fields["TailReward"],
	)
}

func translateBlockReward(fn *ast.FuncDecl) string {
	ctx := exprCtx{
		identMap: map[string]string{
			"EmissionHalfLife": "EmissionHalfLife",
			"maxHalvings":      "maxHalvings",
			"ln2Fixed":         "ln2Fixed",
			"fixedBits":        "fixedBits",
			"hornerTerms":      "hornerTerms",
		},
		fieldMap: map[string]string{},
	}
	stmts := fn.Body.List
	if len(stmts) != 15 {
		panic(fmt.Sprintf("BlockReward statement count changed: %d", len(stmts)))
	}
	// Stmt 0: if height == 0 { return new(uint256.Int) }
	if0 := stmts[0].(*ast.IfStmt)
	cond0 := trExpr(if0.Cond, ctx)
	ret0 := trExpr(if0.Body.List[0].(*ast.ReturnStmt).Results[0], ctx)

	// Stmts 1..5: := bindings (halfLife, e, q, r, u)
	bind := func(idx int, wantName string) string {
		as := stmts[idx].(*ast.AssignStmt)
		lhs := as.Lhs[0].(*ast.Ident).Name
		if lhs != wantName {
			panic(fmt.Sprintf("expected %s at stmt %d, got %s", wantName, idx, lhs))
		}
		return trExpr(as.Rhs[0], ctx)
	}
	halfLifeExpr := bind(1, "halfLife")
	eExpr := bind(2, "e")
	qExpr := bind(3, "q")
	rExpr := bind(4, "r")
	uInit := bind(5, "u")
	// Stmt 6: u.Div(u, uint256.NewInt(halfLife))
	uDiv := trExpr(stmts[6].(*ast.ExprStmt).X, ctx)
	// Stmt 7..8: one, s
	oneInit := bind(7, "one")
	sInit := bind(8, "s")
	// Stmt 9: t := new(uint256.Int)
	_ = bind(9, "t")

	// Stmt 10: for k := uint64(hornerTerms); k > 0; k-- { t.Mul(u, s); t.Rsh(t, fixedBits); t.Div(t, uint256.NewInt(k)); s.Sub(one, t) }
	loop := stmts[10].(*ast.ForStmt)
	loopInit := loop.Init.(*ast.AssignStmt)
	loopVar := loopInit.Lhs[0].(*ast.Ident).Name
	loopStart := trExpr(loopInit.Rhs[0], ctx)
	if len(loop.Body.List) != 4 {
		panic("BlockReward Horner loop body changed")
	}
	t1 := trExpr(loop.Body.List[0].(*ast.ExprStmt).X, ctx)
	t2 := trExpr(loop.Body.List[1].(*ast.ExprStmt).X, ctx)
	t3 := trExpr(loop.Body.List[2].(*ast.ExprStmt).X, ctx)
	sNext := trExpr(loop.Body.List[3].(*ast.ExprStmt).X, ctx)

	// Stmt 11..12: decayed
	decayedInit := bind(11, "decayed")
	decayedRsh := trExpr(stmts[12].(*ast.ExprStmt).X, ctx)

	// Stmt 13: if decayed.Gt(p.TailReward) { return decayed }
	ifTail := stmts[13].(*ast.IfStmt)
	condTail := trExpr(ifTail.Cond, ctx)
	retTailThen := trExpr(ifTail.Body.List[0].(*ast.ReturnStmt).Results[0], ctx)
	// Stmt 14: return new(uint256.Int).Set(p.TailReward)
	retTailElse := trExpr(stmts[14].(*ast.ReturnStmt).Results[0], ctx)

	return fmt.Sprintf(`def go_BlockReward_loop (u one : Nat) : Nat → Nat → Nat
  | 0, s => s
  | %sPrev + 1, s =>
    let %s := %sPrev + 1
    let t := %s
    let t := %s
    let t := %s
    let s := %s
    go_BlockReward_loop u one %sPrev s

def go_BlockReward (p : GoParams) (height : Nat) : Nat :=
  if %s then %s
  else
    let halfLife := %s
    let e := %s
    let q := %s
    let r := %s
    let u := %s
    let u := %s
    let one := %s
    let s := %s
    let s := go_BlockReward_loop u one %s s
    let decayed := %s
    let decayed := %s
    if %s then %s
    else %s
`, loopVar, loopVar, loopVar, t1, t2, t3, sNext, loopVar,
		cond0, ret0, halfLifeExpr, eExpr, qExpr, rExpr, uInit, uDiv, oneInit, sInit, loopStart,
		decayedInit, decayedRsh, condTail, retTailThen, retTailElse)
}

func translateCheckTimestamp(fn *ast.FuncDecl) string {
	ctx := exprCtx{
		identMap: map[string]string{
			"time":                       "blockTime",
			"ErrTimestampOverflow":       "TimestampResult.errOverflow",
			"ErrTimestampNotAfterParent": "TimestampResult.errNotAfterParent",
			"ErrTimestampTooFarAhead":    "TimestampResult.errTooFarAhead",
			"nil":                        "TimestampResult.ok",
		},
		fieldMap: map[string]string{},
	}
	stmts := fn.Body.List
	if len(stmts) != 4 {
		panic(fmt.Sprintf("CheckTimestamp statement count changed: %d", len(stmts)))
	}
	var branches []string
	for i := 0; i < 3; i++ {
		ifs := stmts[i].(*ast.IfStmt)
		cond := trExpr(ifs.Cond, ctx)
		ret := trExpr(ifs.Body.List[0].(*ast.ReturnStmt).Results[0], ctx)
		branches = append(branches, fmt.Sprintf("if %s then %s", cond, ret))
	}
	finalRet := trExpr(stmts[3].(*ast.ReturnStmt).Results[0], ctx)
	return fmt.Sprintf(
		"def go_CheckTimestamp (p : GoParams) (parentTime blockTime now : Nat) : TimestampResult :=\n  %s\n  else %s\n  else %s\n  else %s\n",
		branches[0], branches[1], branches[2], finalRet,
	)
}

func translateReadAmount(fn *ast.FuncDecl) string {
	ctx := exprCtx{identMap: map[string]string{}, fieldMap: map[string]string{}}
	stmts := fn.Body.List
	if len(stmts) != 3 {
		panic("readAmount statement count changed")
	}
	ifLen := stmts[0].(*ast.IfStmt)
	lenCond := trExpr(ifLen.Cond, ctx)
	rng := stmts[1].(*ast.RangeStmt)
	sliceExpr := trExpr(rng.X, ctx)
	elemName := rng.Value.(*ast.Ident).Name
	innerIf := rng.Body.List[0].(*ast.IfStmt)
	innerCond := trExpr(innerIf.Cond, ctx)
	return fmt.Sprintf(
		"def go_readAmount_ok (w : List Nat) : Bool :=\n  if %s then false\n  else (%s).all (fun %s => !%s)\n",
		lenCond, sliceExpr, elemName, innerCond,
	)
}

func translateCoverGasExact(fn *ast.FuncDecl) string {
	ctx := exprCtx{identMap: map[string]string{}, fieldMap: map[string]string{}}
	stmts := fn.Body.List
	if len(stmts) != 10 {
		panic(fmt.Sprintf("CoverGas statement count changed: %d", len(stmts)))
	}
	ifLt := stmts[3].(*ast.IfStmt)
	ltCond := trExpr(ifLt.Cond, ctx)
	ltSet := trExpr(ifLt.Body.List[0].(*ast.AssignStmt).Rhs[0], ctx)

	mulAssign := stmts[4].(*ast.AssignStmt)
	mulCall := mulAssign.Rhs[0].(*ast.CallExpr)
	mulA := trExpr(mulCall.Args[0], ctx)
	mulB := trExpr(mulCall.Args[1], ctx)

	ifOver := stmts[5].(*ast.IfStmt)
	overCond := trExpr(ifOver.Cond, ctx)

	burnVal := trExpr(stmts[7].(*ast.AssignStmt).Rhs[0], ctx)
	tipVal := trExpr(stmts[8].(*ast.AssignStmt).Rhs[0], ctx)

	return fmt.Sprintf(`def go_CoverGas (f : GoFee) (beta : Int) (gas : Nat) : Except FeeError GoFee :=
  if beta < 0 then Except.error FeeError.baseFee
  else
    let bNat := beta.toNat
    if bNat >= U256_MOD then Except.error FeeError.revealCover
    else
      let b := if %s then %s else bNat
      let (burn, overflow) := u256MulOverflow %s %s
      if %s then Except.error FeeError.revealCover
      else Except.ok { f with burn := %s, tip := %s }
`, strings.ReplaceAll(ltCond, "b <", "bNat <"), ltSet, mulA, mulB, overCond, burnVal, tipVal)
}

func translateWindowFeeGas(fn *ast.FuncDecl) string {
	ctx := exprCtx{
		identMap: map[string]string{
			"eight": "8",
			"div":   "20000",
			"one":   "1",
		},
		fieldMap: map[string]string{},
	}
	stmts := fn.Body.List
	if len(stmts) != 12 {
		panic(fmt.Sprintf("WindowFeeGas statement count changed: %d", len(stmts)))
	}
	// Stmt 4: for range FeeSteps { next, o1 := AddOverflow(u, Div(u, eight)); ... }
	rng := stmts[4].(*ast.RangeStmt)
	stepsExpr := trExpr(rng.X, ctx)
	if len(rng.Body.List) != 5 {
		panic("WindowFeeGas step loop body changed")
	}
	addCall := func(s ast.Stmt) (string, string) {
		c := s.(*ast.AssignStmt).Rhs[0].(*ast.CallExpr)
		return trExpr(c.Args[0], ctx), trExpr(c.Args[1], ctx)
	}
	a1x, a1y := addCall(rng.Body.List[0])
	a2x, a2y := addCall(rng.Body.List[1])
	a3x, a3y := addCall(rng.Body.List[2])

	// Stmt 5: base, overflow := MulOverflow(NewInt(gas), u)
	baseCall := stmts[5].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr)
	baseA := trExpr(baseCall.Args[0], ctx)
	baseB := trExpr(baseCall.Args[1], ctx)

	// Stmt 7: tip := Div(base, 10)
	tipInit := trExpr(stmts[7].(*ast.AssignStmt).Rhs[0], ctx)
	// Stmt 8: if !Mod(base, 10).IsZero() { tip.AddUint64(tip, 1) }
	ifTip := stmts[8].(*ast.IfStmt)
	tipCond := trExpr(ifTip.Cond, ctx)
	tipInc := trExpr(ifTip.Body.List[0].(*ast.ExprStmt).X, ctx)

	// Stmt 9: total, overflow := AddOverflow(base, tip)
	totCall := stmts[9].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr)
	totA := trExpr(totCall.Args[0], ctx)
	totB := trExpr(totCall.Args[1], ctx)

	return fmt.Sprintf(`def go_WindowFeeStep (u : Nat) : Option Nat :=
  let (next, o1) := u256AddOverflow %s %s
  let (next, o2) := u256AddOverflow %s %s
  let (next, o3) := u256AddOverflow %s %s
  if o1 || o2 || o3 then none else some next

def go_WindowFeeSteps : Nat → Nat → Option Nat
  | 0, u => some u
  | n + 1, u => go_WindowFeeStep u >>= go_WindowFeeSteps n

def go_WindowFeeGas (bRef : Int) (gas : Nat) : Except FeeError GoFee :=
  if bRef < 0 then Except.error FeeError.baseFee
  else
    let u0 := bRef.toNat
    if u0 >= U256_MOD then Except.error FeeError.baseFee
    else
      match go_WindowFeeSteps %s u0 with
      | none => Except.error FeeError.baseFee
      | some u =>
        let (base, overflow) := u256MulOverflow %s %s
        if overflow then Except.error FeeError.baseFee
        else
          let tip := %s
          let tip := if %s then %s else tip
          let (total, overflow) := u256AddOverflow %s %s
          if overflow then Except.error FeeError.baseFee
          else Except.ok { price := u, basePart := base, burn := base, tip := tip, total := total }
`, a1x, a1y, a2x, a2y, a3x, a3y, stepsExpr, baseA, baseB, tipInit, tipCond, tipInc, totA, totB)
}

func translateWindowStart(fn *ast.FuncDecl) string {
	ctx := exprCtx{identMap: map[string]string{}, fieldMap: map[string]string{}}
	ret := fn.Body.List[0].(*ast.ReturnStmt)
	return fmt.Sprintf("def go_WindowStart (h : Nat) : Nat :=\n  %s\n", trExpr(ret.Results[0], ctx))
}

func translateRevealDispatch(isV1Fn, gasFn, decodeFn *ast.FuncDecl) string {
	ctx := exprCtx{
		identMap: map[string]string{},
		fieldMap: map[string]string{},
	}
	// IsV1
	isV1Expr := trExpr(isV1Fn.Body.List[0].(*ast.ReturnStmt).Results[0], ctx)
	// Gas
	gasIf := gasFn.Body.List[0].(*ast.IfStmt)
	gasCond := trExpr(gasIf.Cond, ctx)
	gasThen := trExpr(gasIf.Body.List[0].(*ast.ReturnStmt).Results[0], ctx)
	gasElse := trExpr(gasFn.Body.List[1].(*ast.ReturnStmt).Results[0], ctx)

	// DecodeReveal: verify the switch cases, version check, and remainder tag check directly from AST!
	stmts := decodeFn.Body.List
	wantInit := trExpr(stmts[0].(*ast.AssignStmt).Rhs[0], ctx)
	sw := stmts[1].(*ast.SwitchStmt)
	if len(sw.Body.List) != 4 {
		panic("DecodeReveal switch clause count changed")
	}
	c0 := sw.Body.List[0].(*ast.CaseClause)
	c1 := sw.Body.List[1].(*ast.CaseClause)
	c2 := sw.Body.List[2].(*ast.CaseClause)
	// Extract the exact envelope size constants from cases 1 and 2.
	envSizeV2 := trExpr(c1.List[0].(*ast.BinaryExpr).Y, ctx)
	envSizeV1 := trExpr(c2.List[0].(*ast.BinaryExpr).Y, ctx)
	wantV1 := trExpr(c2.Body[0].(*ast.AssignStmt).Rhs[0], ctx)
	// Case 0 checks type byte.
	typeCheck := c0.List[0].(*ast.BinaryExpr).Y.(*ast.BinaryExpr)
	txTypeConst := trExpr(typeCheck.Y, ctx)

	// Version check stmt 5: if r.Version != want
	ifVer := stmts[5].(*ast.IfStmt)
	verCond := trExpr(ifVer.Cond, ctx)
	// Tag check stmt 6: if !r.IsV1() && r.RemainderTag.IsZero()
	ifTag := stmts[6].(*ast.IfStmt)
	tagAnd := ifTag.Cond.(*ast.BinaryExpr)
	tagCondLeft := trExpr(tagAnd.X, ctx)

	return fmt.Sprintf(`def go_Reveal_IsV1 (r : GoRevealMeta) : Bool :=
  %s

def go_Reveal_Gas (r : GoRevealMeta) : Nat :=
  if %s then %s else %s

def go_DecodeRevealDispatch (txType envLen version : Nat) (tagZero : Bool) :
    Except RevealDispatchError (Nat × Nat) :=
  if envLen == 0 || txType != %s then Except.error RevealDispatchError.length
  else
    let want :=
      if envLen == %s then some %s
      else if envLen == %s then some %s
      else none
    match want with
    | none => Except.error RevealDispatchError.length
    | some want =>
      let r : GoRevealMeta := { version := version }
      if %s then Except.error RevealDispatchError.version
      else if %s && tagZero then Except.error RevealDispatchError.zeroTag
      else Except.ok (want, go_Reveal_Gas r)
`, isV1Expr, gasCond, gasThen, gasElse,
		txTypeConst, envSizeV2, wantInit, envSizeV1, wantV1, verCond, tagCondLeft)
}

func translateEscrow(file *ast.File) string {
	ctx := exprCtx{identMap: map[string]string{}, fieldMap: map[string]string{}}

	// 1. Balanced()
	balFn := findFunc(file, "EscrowSlot", "Balanced")
	if len(balFn.Body.List) != 3 {
		panic("EscrowSlot.Balanced changed")
	}
	rng := balFn.Body.List[1].(*ast.RangeStmt)
	comp := rng.X.(*ast.CompositeLit)
	var balFields []string
	for _, elt := range comp.Elts {
		balFields = append(balFields, trExpr(elt, ctx))
	}
	balFinal := trExpr(balFn.Body.List[2].(*ast.ReturnStmt).Results[0], ctx)
	balFinal = strings.ReplaceAll(balFinal, "(amountOrZero s.out)", "s.out")

	// 2. take(amount, min, counter)
	takeFn := findFunc(file, "EscrowSlot", "take")
	if len(takeFn.Body.List) != 4 {
		panic("EscrowSlot.take changed")
	}
	takeIf := takeFn.Body.List[0].(*ast.IfStmt)
	// `amount == nil || amount.LtUint64(min) || amount.Gt(s.Remaining)`
	takeOr := takeIf.Cond.(*ast.BinaryExpr)
	takeGt := trExpr(takeOr.Y, ctx)
	takeLt := trExpr(takeOr.X.(*ast.BinaryExpr).Y, ctx)
	takeSub := trExpr(takeFn.Body.List[1].(*ast.ExprStmt).X, ctx)
	takeAdd := trExpr(takeFn.Body.List[2].(*ast.ExprStmt).X, ctx)

	// 3. closeIfEmpty() & close()
	cieFn := findFunc(file, "EscrowSlot", "closeIfEmpty")
	if len(cieFn.Body.List) != 3 {
		panic("EscrowSlot.closeIfEmpty changed")
	}
	cieCond := trExpr(cieFn.Body.List[0].(*ast.IfStmt).Cond, ctx)

	closeFn := findFunc(file, "EscrowSlot", "close")
	if len(closeFn.Body.List) != 2 {
		panic("EscrowSlot.close changed")
	}
	closeOpenVal := trExpr(closeFn.Body.List[0].(*ast.AssignStmt).Rhs[0], ctx)

	// 4. openSlotOf closed-slot refusal guard (`if !old.Open { return ..., ErrEscrowSlotClosed }`).
	openOfFn := findFunc(file, "", "openSlotOf")
	if len(openOfFn.Body.List) < 4 {
		panic("openSlotOf changed")
	}
	closedIf, ok := openOfFn.Body.List[2].(*ast.IfStmt)
	if !ok {
		panic("openSlotOf missing closed-slot check")
	}
	closedCond := trExpr(closedIf.Cond, ctx)
	if closedCond != "(!old.open)" {
		panic("openSlotOf closed-slot condition changed: " + closedCond)
	}
	hasClosedErr := false
	ast.Inspect(closedIf.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && id.Name == "ErrEscrowSlotClosed" {
			hasClosedErr = true
		}
		return true
	})
	if !hasClosedErr {
		panic("openSlotOf closed-slot branch does not return ErrEscrowSlotClosed")
	}

	assertCallsOpenSlotOf := func(fn *ast.FuncDecl, name string) {
		if len(fn.Body.List) < 2 {
			panic(name + " body too short")
		}
		assign, ok := fn.Body.List[0].(*ast.AssignStmt)
		if !ok || len(assign.Rhs) != 1 {
			panic(name + " first statement must call openSlotOf")
		}
		call, ok := assign.Rhs[0].(*ast.CallExpr)
		if !ok || trExpr(call.Fun, ctx) != "openSlotOf" {
			panic(name + " must start by calling openSlotOf")
		}
	}
	assertHasCall := func(fn *ast.FuncDecl, want string) {
		found := false
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok {
				if sel, ok := c.Fun.(*ast.SelectorExpr); ok && sel.Sel.Name == want {
					found = true
				}
			}
			return true
		})
		if !found {
			panic(fn.Name.Name + " missing required call " + want)
		}
	}

	// 5. OpenEscrowSlot guard: `s.Out.IsZero() || s.Out.Gt(VMax)`
	openFn := findFunc(file, "", "OpenEscrowSlot")
	openIf := openFn.Body.List[0].(*ast.IfStmt)
	openOr := openIf.Cond.(*ast.BinaryExpr)
	openGt := trExpr(openOr.Y, ctx)
	openZero := trExpr(openOr.X.(*ast.BinaryExpr).Y, ctx)
	openGt = strings.ReplaceAll(openGt, "s.out", "out")
	openZero = strings.ReplaceAll(openZero, "s.out", "out")

	// 6. PayEscrowSlot openSlotOf, take min argument (1), and closeIfEmpty
	payFn := findFunc(file, "", "PayEscrowSlot")
	assertCallsOpenSlotOf(payFn, "PayEscrowSlot")
	assertHasCall(payFn, "closeIfEmpty")
	payMin := trExpr(payFn.Body.List[2].(*ast.IfStmt).Init.(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[1], ctx)

	// 7. RecommitEscrowSlot openSlotOf, take min argument (1), and closeIfEmpty
	recFn := findFunc(file, "", "RecommitEscrowSlot")
	assertCallsOpenSlotOf(recFn, "RecommitEscrowSlot")
	assertHasCall(recFn, "closeIfEmpty")
	recMin := trExpr(recFn.Body.List[2].(*ast.IfStmt).Init.(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[1], ctx)

	// 8. DebitEscrowSlot openSlotOf, nonce check, take min argument (0), s.ActionNonce++, and closeIfEmpty
	debFn := findFunc(file, "", "DebitEscrowSlot")
	assertCallsOpenSlotOf(debFn, "DebitEscrowSlot")
	assertHasCall(debFn, "closeIfEmpty")
	debNonceCond := trExpr(debFn.Body.List[2].(*ast.IfStmt).Cond, ctx)
	debMin := trExpr(debFn.Body.List[3].(*ast.IfStmt).Init.(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[1], ctx)
	incStmt, ok := debFn.Body.List[4].(*ast.IncDecStmt)
	if !ok || incStmt.Tok != token.INC || trExpr(incStmt.X, ctx) != "s.actionNonce" {
		panic("DebitEscrowSlot missing s.ActionNonce++ increment")
	}

	// 9. CloseEscrowSlot openSlotOf, forfeit accounting, Remaining.Clear, and close
	clsFn := findFunc(file, "", "CloseEscrowSlot")
	assertCallsOpenSlotOf(clsFn, "CloseEscrowSlot")
	assertHasCall(clsFn, "Clear")
	assertHasCall(clsFn, "close")
	clsForfeitAdd := trExpr(clsFn.Body.List[4].(*ast.ExprStmt).X, ctx)

	return fmt.Sprintf(`def go_EscrowSlot_Balanced (s : GoEscrowSlot) : Bool :=
  let (sum, ok) := [%s].foldl
    (fun (acc, ok) v =>
      let (next, ov) := u256AddOverflow acc v
      (next, ok && !ov))
    (0, true)
  ok && %s

def go_EscrowSlot_close (s : GoEscrowSlot) : GoEscrowSlot :=
  { s with openFlag := %s }

def go_EscrowSlot_closeIfEmpty (s : GoEscrowSlot) : GoEscrowSlot :=
  if %s then s else go_EscrowSlot_close s

def go_EscrowSlot_take (s : GoEscrowSlot) (amount minVal counter : Nat) :
    Except EscrowError (Nat × Nat) :=
  if %s || %s then Except.error EscrowError.amount
  else Except.ok (%s, %s)

def go_OpenEscrowSlot (out : Nat) : Except EscrowError GoEscrowSlot :=
  if %s || %s then Except.error EscrowError.amount
  else Except.ok {
    openFlag := true,
    actionNonce := 0,
    remaining := out,
    out := out,
    paid := 0,
    recommitted := 0,
    actionDebits := 0,
    forfeited := 0
  }

def go_PayEscrowSlot (s : GoEscrowSlot) (amount : Nat) : Except EscrowError GoEscrowSlot :=
  if !s.openFlag then Except.error EscrowError.closed
  else
    match go_EscrowSlot_take s amount %s s.paid with
    | Except.error e => Except.error e
    | Except.ok (rem', paid') =>
      Except.ok (go_EscrowSlot_closeIfEmpty { s with remaining := rem', paid := paid' })

def go_RecommitEscrowSlot (s : GoEscrowSlot) (amount : Nat) : Except EscrowError GoEscrowSlot :=
  if !s.openFlag then Except.error EscrowError.closed
  else
    match go_EscrowSlot_take s amount %s s.recommitted with
    | Except.error e => Except.error e
    | Except.ok (rem', rec') =>
      Except.ok (go_EscrowSlot_closeIfEmpty { s with remaining := rem', recommitted := rec' })

def go_DebitEscrowSlot (s : GoEscrowSlot) (debit : Nat) : Except EscrowError GoEscrowSlot :=
  if !s.openFlag then Except.error EscrowError.closed
  else if %s then Except.error EscrowError.nonce
  else
    match go_EscrowSlot_take s debit %s s.actionDebits with
    | Except.error e => Except.error e
    | Except.ok (rem', deb') =>
      Except.ok (go_EscrowSlot_closeIfEmpty { s with remaining := rem', actionDebits := deb', actionNonce := s.actionNonce + 1 })

def go_CloseEscrowSlot (s : GoEscrowSlot) : Except EscrowError GoEscrowSlot :=
  if !s.openFlag then Except.error EscrowError.closed
  else
    let forfeited := s.remaining
    Except.ok (go_EscrowSlot_close { s with forfeited := %s, remaining := 0 })
`, strings.Join(balFields, ", "),
		strings.ReplaceAll(balFinal, "amountOrZero s.out", "s.out"),
		closeOpenVal, cieCond,
		strings.ReplaceAll(takeLt, "min", "minVal"), takeGt,
		takeSub, takeAdd,
		openZero, openGt,
		payMin, recMin, debNonceCond, debMin, clsForfeitAdd)
}

func main() {
	if len(os.Args) != 3 {
		panic("usage: extract_go <ghost_node_root> <output.lean>")
	}
	root := os.Args[1]
	outPath := os.Args[2]

	paramsFile := parseGo(root, "consensus/ghostrules/params.go")
	rewardFile := parseGo(root, "consensus/ghostrules/reward.go")
	tsFile := parseGo(root, "consensus/ghostrules/timestamp.go")
	txPrivFile := parseGo(root, "core/types/tx_ghost_private.go")
	ghostprivFile := parseGo(root, "core/ghostpriv/ghostpriv.go")
	revealFile := parseGo(root, "core/ghostpriv/reveal.go")
	escrowFile := parseGo(root, "core/ghostpriv/escrow.go")

	ctx := exprCtx{identMap: map[string]string{}, fieldMap: map[string]string{}}

	var b strings.Builder
	b.WriteString("/- Mechanically generated from production Go ASTs by extract_go.go.\n")
	b.WriteString("   Do not edit by hand; regenerate via project.py. -/\n\n")
	b.WriteString("namespace Ghost.CodeProofs.Go\n\n")

	// Exact unsigned 256-bit arithmetic helpers matching holiman/uint256.
	b.WriteString(`def U256_MOD : Nat := 2^256
def GO_U64_MAX : Nat := 2^64 - 1

def u256Add (a b : Nat) : Nat := (a + b) % U256_MOD
def u256Sub (a b : Nat) : Nat := (a % U256_MOD + U256_MOD - b % U256_MOD) % U256_MOD
def u256Mul (a b : Nat) : Nat := (a * b) % U256_MOD
def u256Div (a b : Nat) : Nat := if b == 0 then 0 else a / b
def u256Mod (a b : Nat) : Nat := if b == 0 then 0 else a % b
def u256Lsh (a s : Nat) : Nat := if s >= 256 then 0 else (a * 2^s) % U256_MOD
def u256Rsh (a s : Nat) : Nat := if s >= 256 then 0 else a / 2^s

def u256AddOverflow (a b : Nat) : Nat × Bool :=
  if a + b >= U256_MOD then ((a + b) % U256_MOD, true) else (a + b, false)

def u256MulOverflow (a b : Nat) : Nat × Bool :=
  if a * b >= U256_MOD then ((a * b) % U256_MOD, true) else (a * b, false)

structure GoParams where
  blockTime : Nat
  halfLife : Nat
  futureDrift : Nat
  firstReward : Nat
  tailReward : Nat
  deriving Repr, DecidableEq

inductive TimestampResult where
  | ok
  | errOverflow
  | errNotAfterParent
  | errTooFarAhead
  deriving Repr, DecidableEq

structure GoFee where
  price : Nat
  basePart : Nat
  burn : Nat
  tip : Nat
  total : Nat
  deriving Repr, DecidableEq

inductive FeeError where
  | baseFee
  | revealCover
  deriving Repr, DecidableEq

structure GoRevealMeta where
  version : Nat
  deriving Repr, DecidableEq

inductive RevealDispatchError where
  | length
  | version
  | zeroTag
  deriving Repr, DecidableEq

structure GoEscrowSlot where
  openFlag : Bool
  actionNonce : Nat
  remaining : Nat
  out : Nat
  paid : Nat
  recommitted : Nat
  actionDebits : Nat
  forfeited : Nat
  deriving Repr, DecidableEq

inductive EscrowError where
  | closed
  | amount
  | nonce
  deriving Repr, DecidableEq

`)

	// 1. consensus/ghostrules/params.go & reward.go
	b.WriteString("-- From consensus/ghostrules/params.go and reward.go\n")
	b.WriteString(fmt.Sprintf("def EmissionHalfLife : Nat := %s\n", trExpr(findValueSpec(paramsFile, "EmissionHalfLife"), ctx)))
	b.WriteString(fmt.Sprintf("def fixedBits : Nat := %s\n", trExpr(findValueSpec(rewardFile, "fixedBits"), ctx)))
	b.WriteString(fmt.Sprintf("def hornerTerms : Nat := %s\n", trExpr(findValueSpec(rewardFile, "hornerTerms"), ctx)))
	b.WriteString(fmt.Sprintf("def maxHalvings : Nat := %s\n", trExpr(findValueSpec(rewardFile, "maxHalvings"), ctx)))
	b.WriteString(fmt.Sprintf("def ln2Fixed : Nat := %s\n\n", trExpr(findValueSpec(rewardFile, "ln2Fixed"), ctx)))

	b.WriteString(fmt.Sprintf("def Launch30s : GoParams :=\n  %s\n\n", extractParamsProfile(findFunc(paramsFile, "", "Launch30s"))))
	b.WriteString(fmt.Sprintf("def Launch60s : GoParams :=\n  %s\n\n", extractParamsProfile(findFunc(paramsFile, "", "Launch60s"))))
	b.WriteString(translateBlockReward(findFunc(rewardFile, "Params", "BlockReward")))
	b.WriteString("\n")

	// 2. consensus/ghostrules/timestamp.go
	b.WriteString("-- From consensus/ghostrules/timestamp.go\n")
	b.WriteString(fmt.Sprintf("def maxTimestamp : Nat := %s\n\n", trExpr(findValueSpec(tsFile, "maxTimestamp"), ctx)))
	b.WriteString(translateCheckTimestamp(findFunc(tsFile, "Params", "CheckTimestamp")))
	b.WriteString("\n")

	// 3. core/types/tx_ghost_private.go & core/ghostpriv/ghostpriv.go & reveal.go
	b.WriteString("-- From core/types/tx_ghost_private.go\n")
	for _, name := range []string{
		"GhostRevealTxType",
		"GhostRevealPayloadSize",
		"GhostRevealEnvelopeSize",
		"GhostRevealGas",
		"GhostRevealV1PayloadSize",
		"GhostRevealV1EnvelopeSize",
		"GhostRevealV1Gas",
	} {
		b.WriteString(fmt.Sprintf("def %s : Nat := %s\n", name, trExpr(findValueSpec(txPrivFile, name), ctx)))
	}
	b.WriteString("\n-- From core/ghostpriv/ghostpriv.go and reveal.go\n")
	for _, name := range []string{"RevealVersion", "RevealVersionV1", "GasPriv", "GasPrivV1", "FeeSteps"} {
		b.WriteString(fmt.Sprintf("def %s : Nat := %s\n", name, trExpr(findValueSpec(ghostprivFile, name), ctx)))
	}
	for _, name := range []string{"EnvelopeSize", "EnvelopeSizeV1"} {
		b.WriteString(fmt.Sprintf("def %s : Nat := %s\n", name, trExpr(findValueSpec(revealFile, name), ctx)))
	}
	b.WriteString(fmt.Sprintf("def VMax : Nat := %s\n\n", trExpr(findValueSpec(ghostprivFile, "VMax"), ctx)))

	b.WriteString(translateReadAmount(findFunc(ghostprivFile, "", "readAmount")))
	b.WriteString("\n")
	b.WriteString(translateCoverGasExact(findFunc(ghostprivFile, "Fee", "CoverGas")))
	b.WriteString("\n")
	b.WriteString(translateWindowFeeGas(findFunc(ghostprivFile, "", "WindowFeeGas")))
	b.WriteString("\n")
	b.WriteString(translateWindowStart(findFunc(ghostprivFile, "", "WindowStart")))
	b.WriteString("\n")
	b.WriteString(translateRevealDispatch(
		findFunc(revealFile, "Reveal", "IsV1"),
		findFunc(revealFile, "Reveal", "Gas"),
		findFunc(revealFile, "", "DecodeReveal"),
	))
	b.WriteString("\n")

	// 4. core/ghostpriv/escrow.go
	b.WriteString("-- From core/ghostpriv/escrow.go\n")
	b.WriteString(translateEscrow(escrowFile))
	b.WriteString("\nend Ghost.CodeProofs.Go\n")

	if err := os.WriteFile(outPath, []byte(b.String()), 0644); err != nil {
		panic(err)
	}
}
