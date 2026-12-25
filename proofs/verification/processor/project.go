// Project the selected StateProcessor.Process control flow. Expressions
// outside the small grammar below must be reviewed before translation.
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
)

func require(ok bool, msg string, args ...any) {
	if !ok {
		fmt.Fprintf(os.Stderr, "unsupported processor AST: "+msg+"\n", args...)
		os.Exit(1)
	}
}

func text(n ast.Node) string {
	if n == nil {
		return ""
	}
	var buf bytes.Buffer
	err := format.Node(&buf, token.NewFileSet(), n)
	require(err == nil, "cannot print node: %v", err)
	return buf.String()
}

func body(root, path, recv, method string) []ast.Stmt {
	file, err := parser.ParseFile(token.NewFileSet(), filepath.Join(root, path), nil, 0)
	require(err == nil, "parsing %s: %v", path, err)
	var found []ast.Stmt
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != method {
			continue
		}
		var typ string
		if fn.Recv != nil {
			typ = text(fn.Recv.List[0].Type)
		}
		if typ == recv {
			require(found == nil, "duplicate %s", method)
			found = fn.Body.List
		}
	}
	require(found != nil, "missing %s", method)
	return found
}

func expect(n ast.Node, want string) {
	got := text(n)
	require(got == want, "want %q, got %q", want, got)
}

func guard(n ast.Stmt, init, cond string) *ast.IfStmt {
	g, ok := n.(*ast.IfStmt)
	require(ok && g.Else == nil && len(g.Body.List) == 1, "expected single guard, got %s", text(n))
	expect(g.Init, init)
	expect(g.Cond, cond)
	return g
}

func abort(n ast.Stmt, init, cond, err string) {
	g := guard(n, init, cond)
	expect(g.Body.List[0], "return nil, nil, 0, "+err)
}

const txError = `fmt.Errorf("could not apply tx %d [%v]: %w", i, tx.Hash().Hex(), err)`

// Translate the condition, including order and polarity, from Go.
func condition(x ast.Expr, kind string) string {
	switch text(x) {
	case "tx.IsGhostReveal()":
		return "isGhostRevealType " + kind
	case "p.config.IsEnabledByTime(p.config.GetEIP4895TransitionTime, &blockTime)":
		return "b.byTime"
	case "p.config.IsEnabled(p.config.GetEIP4895Transition, blockNumber)":
		return "b.byHeight"
	case "len(withdrawals) > 0":
		return "decide (b.withdrawals > 0)"
	}
	switch e := x.(type) {
	case *ast.ParenExpr:
		return "(" + condition(e.X, kind) + ")"
	case *ast.UnaryExpr:
		require(e.Op == token.NOT, "unary operator %v", e.Op)
		return "!" + condition(e.X, kind)
	case *ast.BinaryExpr:
		switch e.Op {
		case token.LAND, token.LOR:
			return condition(e.X, kind) + " " + e.Op.String() + " " + condition(e.Y, kind)
		case token.EQL:
			expect(e.X, "tx.Type()")
			rhs, ok := e.Y.(*ast.SelectorExpr)
			require(ok, "expected named type, got %s", text(e.Y))
			expect(rhs.X, "types")
			return kind + " == node" + rhs.Sel.Name
		}
	}
	require(false, "condition %s", text(x))
	return ""
}

// Each accepted call fixes its arguments, in particular the state,
// genesis, header, gas pointer, and shared root cursor.
var calls = map[string]string{
	"applyGhostPublicRoot(p.config, statedb, header, p.bc, genesis, blockHash, tx, usedGas, &roots, bindings)":         "publicRoot",
	"applyGhostBindingTx(p.config, gp, statedb, header, p.bc.Genesis().Hash(), blockHash, tx, usedGas, vmenv, &roots)": "binding",
	"applyGhostBundle(p.config, gp, statedb, header, p.bc, p.bc.Genesis().Hash(), blockHash, tx, usedGas)":             "bundle",
	"ApplyPolicyAction(p.config, p.bc, gp, statedb, header, p.bc.Genesis().Hash(), blockHash, tx, usedGas, cfg)":       "policyAction",
	"applyGhostReveal(p.config, gp, statedb, header, p.bc, p.bc.Genesis().Hash(), blockHash, tx, usedGas)":             "reveal",
	"applyTransaction(msg, p.config, gp, statedb, blockNumber, blockHash, tx, usedGas, vmenv)":                         "accountMsg",
}

func assignment(s ast.Stmt, op token.Token) string {
	a, ok := s.(*ast.AssignStmt)
	require(ok && a.Tok == op && len(a.Lhs) == 2 && len(a.Rhs) == 1, "handler assignment %s", text(s))
	expect(a.Lhs[0], "receipt")
	expect(a.Lhs[1], "err")
	name := calls[text(a.Rhs[0])]
	require(name != "", "handler %s", text(a.Rhs[0]))
	return "." + name
}

// Consume a whole route. Branch arms have a terminating continue.
// Only the final fallthrough is allowed to reach the bottom directly.
func plan(stmts []ast.Stmt, fallthroughArm bool) string {
	s := stmts
	take := func() ast.Stmt {
		require(len(s) > 0, "incomplete transaction arm")
		first := s[0]
		s = s[1:]
		return first
	}
	pre := "chain"
	if fallthroughArm {
		pre = "account"
		expect(take(), "msg, err := TransactionToMessage(tx, signer, header.BaseFee)")
		abort(take(), "", "err != nil", txError)
	} else {
		g := guard(take(), "", "p.bc == nil")
		ret, ok := g.Body.List[0].(*ast.ReturnStmt)
		require(ok && len(ret.Results) == 4, "missing chain error")
		expect(ret.Results[0], "nil")
		expect(ret.Results[1], "nil")
		expect(ret.Results[2], "0")
		call, ok := ret.Results[3].(*ast.CallExpr)
		require(ok && len(call.Args) == 3, "chain error")
		expect(call.Fun, "fmt.Errorf")
		expect(call.Args[1], "i")
		expect(call.Args[2], "tx.Hash().Hex()")
		if len(s) > 0 && text(s[0]) == "genesis := p.bc.Genesis().Hash()" {
			take()
			pre = "chainAndScan"
		}
	}
	expect(take(), "statedb.SetTxContext(tx.Hash(), i)")
	if pre == "chainAndScan" {
		expect(take(), "bindings, err := ghostBlockBindings(statedb, genesis, block.Transactions()[i+1:])")
		abort(take(), "", "err != nil", txError)
	}
	var handler string
	action := take()
	if declaration, ok := action.(*ast.DeclStmt); ok {
		decl, valid := declaration.Decl.(*ast.GenDecl)
		require(valid && decl.Tok == token.VAR && len(decl.Specs) == 2, "policy locals")
		expect(decl.Specs[0], "receipt *types.Receipt")
		expect(decl.Specs[1], "err error")
		branch, ok := take().(*ast.IfStmt)
		require(ok && branch.Init == nil && len(branch.Body.List) == 1, "policy branch")
		other, ok := branch.Else.(*ast.BlockStmt)
		require(ok && len(other.List) == 1, "reveal branch")
		handler = fmt.Sprintf("(if %s then %s else %s)", condition(branch.Cond, "t"),
			assignment(branch.Body.List[0], token.ASSIGN), assignment(other.List[0], token.ASSIGN))
	} else {
		handler = assignment(action, token.DEFINE)
	}
	abort(take(), "", "err != nil", txError)
	expect(take(), "receipts = append(receipts, receipt)")
	logs := len(s) > 0 && text(s[0]) == "allLogs = append(allLogs, receipt.Logs...)"
	if logs {
		take()
	}
	if !fallthroughArm {
		expect(take(), "continue")
	}
	require(len(s) == 0, "extra statements after %s", handler)
	return fmt.Sprintf("some ⟨%s, .%s, %t⟩", handler, pre, logs)
}

func dispatch(s ast.Stmt) {
	loop, ok := s.(*ast.RangeStmt)
	require(ok && loop.Tok == token.DEFINE && len(loop.Body.List) > 1, "transaction range")
	expect(loop.Key, "i")
	expect(loop.Value, "tx")
	expect(loop.X, "block.Transactions()")
	arms := loop.Body.List
	abort(arms[0], "err := types.CheckTxType(tx)", "err != nil", txError)
	fmt.Println("def nodePlan (t : Nat) : Option Plan :=")
	fmt.Println("  if !admittedTxType t then none")
	arms = arms[1:]
	for len(arms) > 0 {
		branch, ok := arms[0].(*ast.IfStmt)
		if !ok {
			break
		}
		require(branch.Init == nil && branch.Else == nil, "dispatch guard")
		fmt.Printf("  else if %s then %s\n", condition(branch.Cond, "t"), plan(branch.Body.List, false))
		arms = arms[1:]
	}
	fmt.Printf("  else %s\n\n", plan(arms, true))
	fmt.Println("def nodeAppend (a : Output) (t : Tx) : Output :=")
	fmt.Println("  { receipts := a.receipts ++ [t.receipt]")
	fmt.Println("    logs := a.logs ++ (if (nodePlan t.kind).any Plan.copyLogs then t.logs else [])")
	fmt.Println("    gas := t.gasAfter }")
	fmt.Println()
}

const processor = "core/state_processor.go"

func process(root string) {
	s := body(root, processor, "*StateProcessor", "Process")
	require(len(s) == 13, "Process has %d statements", len(s))
	decl, ok := s[0].(*ast.DeclStmt)
	require(ok, "missing accumulator declarations")
	start := decl.Decl.(*ast.GenDecl)
	fields := []string{
		"receipts types.Receipts", "usedGas = new(uint64)", "header = block.Header()",
		"blockHash = block.Hash()", "blockNumber = block.Number()", "allLogs []*types.Log",
		"gp = new(GasPool).AddGas(block.GasLimit())",
	}
	require(start.Tok == token.VAR && len(start.Specs) == len(fields), "accumulator count")
	for i, field := range fields {
		expect(start.Specs[i], field)
	}
	// Ignore fork-specific state changes and EVM setup. Reject any new
	// access to the accumulators, exit or finalization in this prelude.
	for _, stmt := range s[1:5] {
		ast.Inspect(stmt, func(n ast.Node) bool {
			switch e := n.(type) {
			case *ast.Ident:
				switch e.Name {
				case "receipts", "allLogs", "usedGas", "Finalize":
					require(false, "prelude accesses %s", e.Name)
				}
			case *ast.ReturnStmt, *ast.BranchStmt:
				require(false, "unexpected prelude exit")
			}
			return true
		})
	}
	expect(s[5], "var roots ghostPublicRoots")
	dispatch(s[6])
	abort(s[7], "err := roots.finish()", "err != nil",
		`fmt.Errorf("could not apply the block's public root: %w", err)`)
	expect(s[8], "withdrawals := block.Withdrawals()")
	expect(s[9], "blockTime := block.Time()")
	g, ok := s[10].(*ast.IfStmt)
	require(ok && g.Init == nil && g.Else == nil && len(g.Body.List) == 1, "withdrawal guard")
	expect(g.Body.List[0], `return nil, nil, 0, fmt.Errorf("withdrawals before shanghai")`)
	expect(s[11], "p.engine.Finalize(p.bc, header, statedb, block.Transactions(), block.Uncles(), withdrawals)")
	expect(s[12], "return receipts, allLogs, *usedGas, nil")
	fmt.Println("def nodeComplete (ready : Bool) (b : Block) (out : Output) : Report :=")
	fmt.Println("  if !ready then { failure := some .unfinished }")
	fmt.Printf("  else if %s then { failure := some .withdrawals }\n", condition(g.Cond, "t"))
	fmt.Println("  else { out, finalized := 1 }")
}

func main() {
	require(len(os.Args) == 2, "expected node directory")
	root := os.Args[1]
	fmt.Println("-- Generated from the selected Go AST by project.go.")
	fmt.Print("import ProcessorSpec\n\nnamespace Ghost.Processor\nopen Ghost.TxGate\n\n")
	process(root)
	bindings(root)
	fmt.Println("\nend Ghost.Processor")
}

// Accept only a guard returning a non-nil error in the second result.
func failed(s ast.Stmt, init, cond string) {
	g := guard(s, init, cond)
	ret, ok := g.Body.List[0].(*ast.ReturnStmt)
	require(ok && len(ret.Results) == 2, "guard must return an error")
	expect(ret.Results[0], "nil")
	switch e := ret.Results[1].(type) {
	case *ast.CallExpr:
		expect(e.Fun, "fmt.Errorf")
	case *ast.Ident:
		expect(e, "err")
	case *ast.SelectorExpr:
		expect(e.X, "ghostpriv")
	default:
		require(false, "unexpected error expression %s", text(e))
	}
}

func bindings(root string) {
	s := body(root, processor, "", "ghostBlockBindings")
	require(len(s) == 3, "binding collector")
	expect(s[0], "var bindings []types.GhostBinding")
	loop, ok := s[1].(*ast.RangeStmt)
	require(ok && loop.Tok == token.DEFINE && len(loop.Body.List) == 5, "binding range")
	expect(loop.Key, "_")
	expect(loop.Value, "tx")
	expect(loop.X, "txs")
	arms := loop.Body.List
	repeat := guard(arms[0], "", "tx.Type() == types.GhostPublicRootTxType")
	expect(repeat.Body.List[0], "return nil, ghostpriv.ErrPublicRootRepeated")
	expect(arms[1], "_, carried, ok := tx.GhostBinding()")
	expect(guard(arms[2], "", "!ok").Body.List[0], "continue")
	expect(arms[3], "hash, _ := tx.GhostBindingTxHash(genesis)")
	expect(arms[4], "bindings = append(bindings, ghostpriv.NodeBinding(statedb, carried.Account(), hash))")
	expect(s[2], "return bindings, nil")
	// The recorder uses concrete typed transactions. For them the
	// GhostBinding type assertion agrees with GhostBindingTx.txType.
	const typed = "core/types/tx_ghost_public_root.go"
	typedBinding := body(root, typed, "*Transaction", "GhostBinding")
	require(len(typedBinding) == 3, "binding extraction")
	expect(typedBinding[0], "inner, ok := tx.inner.(*GhostBindingTx)")
	expect(guard(typedBinding[1], "", "!ok").Body.List[0], "return 0, GhostBinding{}, false")
	expect(typedBinding[2], "return inner.SchemeID(), inner.Binding, true")
	kind := body(root, typed, "*GhostBindingTx", "txType")
	require(len(kind) == 1, "binding type")
	expect(kind[0], "return GhostBindingTxType")
	fmt.Println("\ndef nodeScan : List Tx → Option (List Nat)")
	fmt.Println("  | [] => some []")
	fmt.Println("  | tx :: xs =>")
	fmt.Printf("    if %s then none\n", condition(repeat.Cond, "tx.kind"))
	fmt.Println("    else if tx.kind == nodeGhostBindingTxType then (nodeScan xs).map (tx.atRoot :: ·)")
	fmt.Println("    else nodeScan xs")

	// Projection of the list part of the public-root acceptance check.
	// Other checks, including verifier and chain ID, are handler inputs.
	const public = "core/ghostpriv/publicroot.go"
	decode := body(root, public, "", "DecodePublicRoot")
	require(len(decode) == 9, "public root decoder")
	expect(decode[2], "n := int(binary.BigEndian.Uint16(p[offRootCount:]))")
	failed(decode[3], "", "n < 1")
	init, ok := decode[5].(*ast.AssignStmt)
	require(ok && len(init.Lhs) == 1 && len(init.Rhs) == 1 && init.Tok == token.DEFINE, "decoded root")
	expect(init.Lhs[0], "r")
	addr, ok := init.Rhs[0].(*ast.UnaryExpr)
	require(ok && addr.Op == token.AND, "decoded root allocation")
	lit, ok := addr.X.(*ast.CompositeLit)
	require(ok && len(lit.Elts) == 4, "public root fields")
	expect(lit.Type, "PublicRoot")
	expect(lit.Elts[3], "Bindings: make([]types.GhostBinding, n)")
	fill, ok := decode[7].(*ast.RangeStmt)
	require(ok && fill.Tok == token.DEFINE && fill.Value == nil && len(fill.Body.List) == 1, "root binding order")
	expect(fill.Key, "i")
	expect(fill.X, "n")
	expect(fill.Body.List[0], "copy(r.Bindings[i][:], p[offRootBindings+i*PublicBindingSize:])")
	expect(decode[8], "return r, nil")
	check := body(root, public, "", "CheckPublicRoot")
	require(len(check) == 9, "public root validation")
	expect(check[0], "r, err := DecodePublicRoot(envelope)")
	failed(check[1], "", "err != nil")
	failed(check[5], "", "len(r.Bindings) != len(bindings)")
	verify, ok := check[6].(*ast.RangeStmt)
	require(ok && verify.Tok == token.DEFINE && verify.Value == nil && len(verify.Body.List) == 1, "root comparison")
	expect(verify.Key, "i")
	expect(verify.X, "bindings")
	failed(verify.Body.List[0], "", "r.Bindings[i] != bindings[i]")
	failed(check[7], "err := VerifyPublicRoot(verifier, NewPublicRootInputs(chainID, env.Genesis, bindings), r.Proof)", "err != nil")
	expect(check[8], "return r, nil")

	install := body(root, processor, "", "applyGhostPublicRoot")
	require(len(install) == 7, "public root installation")
	failed(install[0], "", "tx.Type() != types.GhostPublicRootTxType")
	failed(install[1], "", "roots.root != nil")
	expect(install[3], "root, err := ghostpriv.CheckPublicRoot(env, ghostpriv.ActiveVerifier(), tx.GhostPublicRootEnvelope(), bindings)")
	failed(install[4], "", "err != nil")
	expect(install[5], "roots.root = root")
	expect(install[6], "return ghostNativeReceipt(config, statedb, header, blockHash, tx, 0, usedGas), nil")
	fmt.Println("\ndef nodeInstall (c : Cursor) (xs : List Tx) (listed : List Nat) : Option Cursor :=")
	fmt.Println("  if c == .empty && !listed.isEmpty && nodeScan xs == some listed then")
	fmt.Println("    some (.loaded listed 0)")
	fmt.Println("  else none")

	consume := body(root, processor, "", "applyGhostBindingTx")
	require(len(consume) == 15, "binding consumption")
	expect(consume[0], "scheme, carried, ok := tx.GhostBinding()")
	failed(consume[1], "", "!ok")
	failed(consume[2], "", "roots.root == nil")
	failed(consume[3], "", "roots.next >= len(roots.root.Bindings)")
	failed(consume[4], "err := tx.CheckGhostBindingShape()", "err != nil")
	failed(consume[5], "chainID := config.GetChainID()", "chainID == nil || tx.ChainId().Cmp(chainID) != 0")
	expect(consume[6], "hash, _ := tx.GhostBindingTxHash(genesis)")
	expect(consume[7], "node, verifiedScheme, err := ghostpriv.CheckBindingForBlock(statedb, scheme, carried, hash, header.Number.Uint64())")
	failed(consume[8], "", "err != nil")
	failed(consume[9], "", "node != roots.root.Bindings[roots.next]")
	expect(consume[10], "roots.next++")
	expect(consume[11], "recordedIdentity := types.GhostRecordedKeyIdentity(statedb, carried.Account())")
	expect(consume[12], "msg, err := ghostBindingMessage(tx, verifiedScheme, carried, recordedIdentity, header.BaseFee)")
	failed(consume[13], "", "err != nil")
	expect(consume[14], "return applyTransaction(msg, config, gp, statedb, header.Number, blockHash, tx, usedGas, evm)")
	fmt.Println("\ndef nodeConsume (c : Cursor) (current : Nat) : Option Cursor :=")
	fmt.Println("  match c with")
	fmt.Println("  | .empty => none")
	fmt.Println("  | .loaded bs n =>")
	fmt.Println("    if n ≥ bs.length then none")
	fmt.Println("    else if bs[n]? == some current then some (.loaded bs (n + 1)) else none")

	finish := body(root, processor, "*ghostPublicRoots", "finish")
	require(len(finish) == 2, "finish check")
	end := guard(finish[0], "", "r.root != nil && r.next != len(r.root.Bindings)")
	expect(end.Body.List[0], `return fmt.Errorf("%w: root of %d, block of %d", ghostpriv.ErrPublicRootCount, len(r.root.Bindings), r.next)`)
	expect(finish[1], "return nil")
	fmt.Println("\ndef nodeReady : Cursor → Bool")
	fmt.Println("  | .empty => true")
	fmt.Println("  | .loaded bs n => n == bs.length")
}
