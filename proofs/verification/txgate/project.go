// Emit transaction type gate, account scheme, reveal layout, precompile and
// policy factory constants and AST-checked branches from the selected node.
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
	"regexp"
	"strconv"
	"strings"
)

func text(n ast.Node) string {
	var out bytes.Buffer
	if err := format.Node(&out, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return out.String()
}

func parse(root, rel string) *ast.File {
	f, err := parser.ParseFile(token.NewFileSet(), filepath.Join(root, rel), nil, 0)
	if err != nil {
		panic(rel + ": " + err.Error())
	}
	return f
}

func evalUint(expr ast.Expr, consts map[string]ast.Expr, seen map[string]bool) uint64 {
	switch e := expr.(type) {
	case *ast.BasicLit:
		if e.Kind != token.INT {
			panic("expected int literal, got " + e.Value)
		}
		v, err := strconv.ParseUint(strings.ReplaceAll(e.Value, "_", ""), 0, 64)
		if err != nil {
			panic(err)
		}
		return v
	case *ast.Ident:
		if seen[e.Name] {
			panic("cyclic const " + e.Name)
		}
		rhs, ok := consts[e.Name]
		if !ok {
			panic("unknown const " + e.Name)
		}
		seen[e.Name] = true
		v := evalUint(rhs, consts, seen)
		delete(seen, e.Name)
		return v
	case *ast.SelectorExpr:
		name := e.Sel.Name
		rhs, ok := consts[name]
		if !ok {
			panic("unknown selector const " + text(e))
		}
		return evalUint(rhs, consts, seen)
	case *ast.BinaryExpr:
		l := evalUint(e.X, consts, seen)
		r := evalUint(e.Y, consts, seen)
		switch e.Op {
		case token.ADD:
			return l + r
		case token.SUB:
			return l - r
		case token.MUL:
			return l * r
		default:
			panic("unsupported binary op " + e.Op.String())
		}
	case *ast.ParenExpr:
		return evalUint(e.X, consts, seen)
	default:
		panic("unsupported uint expr " + text(expr))
	}
}

func evalString(expr ast.Expr, consts map[string]ast.Expr) string {
	switch e := expr.(type) {
	case *ast.BasicLit:
		if e.Kind != token.STRING {
			panic("expected string literal, got " + e.Value)
		}
		s, err := strconv.Unquote(e.Value)
		if err != nil {
			panic(err)
		}
		return s
	case *ast.Ident:
		rhs, ok := consts[e.Name]
		if !ok {
			panic("unknown string const " + e.Name)
		}
		return evalString(rhs, consts)
	case *ast.CallExpr:
		if text(e.Fun) == "[]byte" && len(e.Args) == 1 {
			return evalString(e.Args[0], consts)
		}
		panic("unsupported string call " + text(e))
	default:
		panic("unsupported string expr " + text(expr))
	}
}

func byteList(s string) string {
	parts := make([]string, len(s))
	for i, b := range []byte(s) {
		parts[i] = strconv.Itoa(int(b))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func hexList(vals []uint64) string {
	parts := make([]string, len(vals))
	for i, v := range vals {
		parts[i] = fmt.Sprintf("0x%02x", v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func hex16List(vals []uint64) string {
	parts := make([]string, len(vals))
	for i, v := range vals {
		parts[i] = fmt.Sprintf("0x%04x", v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func collectDecls(files []*ast.File) (map[string]ast.Expr, map[string]*ast.FuncDecl) {
	vals := map[string]ast.Expr{}
	funcs := map[string]*ast.FuncDecl{}
	for _, f := range files {
		for _, d := range f.Decls {
			switch decl := d.(type) {
			case *ast.GenDecl:
				for _, spec := range decl.Specs {
					vs, ok := spec.(*ast.ValueSpec)
					if !ok || len(vs.Names) != 1 || len(vs.Values) != 1 {
						continue
					}
					vals[vs.Names[0].Name] = vs.Values[0]
				}
			case *ast.FuncDecl:
				if decl.Recv == nil {
					funcs[decl.Name.Name] = decl
				} else {
					funcs[text(decl.Recv.List[0].Type)+"."+decl.Name.Name] = decl
				}
			}
		}
	}
	return vals, funcs
}

func parseAddressExpr(expr ast.Expr) string {
	s := text(expr)
	hexRe := regexp.MustCompile(`^common\.HexToAddress\("(0x[0-9a-fA-F]{40})"\)$`)
	if m := hexRe.FindStringSubmatch(s); m != nil {
		return m[1]
	}
	byteRe := regexp.MustCompile(`^common\.BytesToAddress\(\[\]byte\{(0x[0-9a-fA-F]{2})\}\)$`)
	if m := byteRe.FindStringSubmatch(s); m != nil {
		return m[1]
	}
	panic("unexpected address expression: " + s)
}

func opcodeList(expr ast.Expr, vals map[string]ast.Expr) []uint64 {
	lit, ok := expr.(*ast.CompositeLit)
	if !ok {
		panic("expected composite literal for opcode list")
	}
	out := make([]uint64, 0, len(lit.Elts))
	for _, elt := range lit.Elts {
		out = append(out, evalUint(elt, vals, map[string]bool{}))
	}
	return out
}

func main() {
	if len(os.Args) != 2 {
		panic("expected selected node directory")
	}
	root := os.Args[1]
	paths := []string{
		"core/types/transaction.go",
		"core/types/tx_ghost_account.go",
		"core/types/tx_ghost_private.go",
		"core/types/tx_ghost_policy.go",
		"core/types/tx_ghost_action.go",
		"core/types/tx_ghost_bundle.go",
		"core/types/tx_ghost_public_root.go",
		"core/types/tx_ghost_direct_reveal.go",
		"core/types/transaction_signing.go",
		"core/ghostpriv/ghostpriv.go",
		"core/ghostpriv/policy_action.go",
		"core/ghostpriv/preimage.go",
		"core/ghostpriv/reveal.go",
		"core/ghosttree/lookup.go",
		"core/ghosttree/pages.go",
		"core/vm/opcodes.go",
		"core/vm/contracts_ghost.go",
		"core/vm/statement_checker.go",
		"core/vm/frozen_policy.go",
		"params/ghost/accounttx.go",
		"params/ghost/policy.go",
		"params/ghost/privaccounts.go",
		"params/ghost/proofadmit.go",
	}
	files := make([]*ast.File, len(paths))
	for i, p := range paths {
		files[i] = parse(root, p)
	}
	vals, funcs := collectDecls(files)
	u := func(name string) uint64 {
		rhs, ok := vals[name]
		if !ok {
			panic("missing constant " + name)
		}
		return evalUint(rhs, vals, map[string]bool{})
	}
	str := func(name string) string {
		rhs, ok := vals[name]
		if !ok {
			panic("missing string constant " + name)
		}
		return evalString(rhs, vals)
	}

	// 1. Extract CheckTxType switch arms from core/types/transaction_signing.go.
	checkTxFn := funcs["CheckTxType"]
	if checkTxFn == nil {
		panic("missing CheckTxType")
	}
	var admittedTypes, secpTypes []uint64
	checkDefaultRefuses := false
	ast.Inspect(checkTxFn.Body, func(n ast.Node) bool {
		sw, ok := n.(*ast.SwitchStmt)
		if !ok {
			return true
		}
		for _, stmt := range sw.Body.List {
			cc, ok := stmt.(*ast.CaseClause)
			if !ok {
				continue
			}
			bodyText := text(cc)
			switch {
			case cc.List == nil:
				if strings.Contains(bodyText, "ErrTxTypeNotSupported") {
					checkDefaultRefuses = true
				}
			case strings.Contains(bodyText, "return nil"):
				for _, e := range cc.List {
					admittedTypes = append(admittedTypes, evalUint(e, vals, map[string]bool{}))
				}
			case strings.Contains(bodyText, "ErrSecp256k1TxType"):
				for _, e := range cc.List {
					secpTypes = append(secpTypes, evalUint(e, vals, map[string]bool{}))
				}
			}
		}
		return false
	})
	if len(admittedTypes) == 0 || len(secpTypes) == 0 {
		panic("failed to extract CheckTxType cases")
	}

	// 2. Extract IsGhostReveal switch arm from core/types/tx_ghost_private.go.
	isRevealFn := funcs["*Transaction.IsGhostReveal"]
	if isRevealFn == nil {
		panic("missing IsGhostReveal")
	}
	var revealTypes []uint64
	ast.Inspect(isRevealFn.Body, func(n ast.Node) bool {
		cc, ok := n.(*ast.CaseClause)
		if !ok || cc.List == nil {
			return true
		}
		if strings.Contains(text(cc), "return true") {
			for _, e := range cc.List {
				revealTypes = append(revealTypes, evalUint(e, vals, map[string]bool{}))
			}
		}
		return true
	})

	// 3. Extract decodeTyped switch arms from core/types/transaction.go.
	decodeTypedFn := funcs["*Transaction.decodeTyped"]
	if decodeTypedFn == nil {
		panic("missing decodeTyped")
	}
	var decodedTypes []uint64
	ast.Inspect(decodeTypedFn.Body, func(n ast.Node) bool {
		cc, ok := n.(*ast.CaseClause)
		if !ok || cc.List == nil {
			return true
		}
		for _, e := range cc.List {
			decodedTypes = append(decodedTypes, evalUint(e, vals, map[string]bool{}))
		}
		return true
	})

	// 4. Extract accepted schemes from ghostSchemeSizes, GhostCanonicalScheme,
	// and signatureVerifySizes.
	schemeSizesFn := funcs["ghostSchemeSizes"]
	if schemeSizesFn == nil {
		panic("missing ghostSchemeSizes")
	}
	var accountSchemes []uint64
	ast.Inspect(schemeSizesFn.Body, func(n ast.Node) bool {
		cc, ok := n.(*ast.CaseClause)
		if !ok || cc.List == nil {
			return true
		}
		if strings.Contains(text(cc), ", true") {
			for _, e := range cc.List {
				accountSchemes = append(accountSchemes, evalUint(e, vals, map[string]bool{}))
			}
		}
		return true
	})

	canonFn := funcs["GhostCanonicalScheme"]
	if canonFn == nil {
		panic("missing GhostCanonicalScheme")
	}
	var rescueCanonTarget uint64
	ast.Inspect(canonFn.Body, func(n ast.Node) bool {
		ifs, ok := n.(*ast.IfStmt)
		if !ok {
			return true
		}
		if strings.Contains(text(ifs.Cond), "GhostSchemeSLHDSARescue") {
			for _, bs := range ifs.Body.List {
				if ret, ok := bs.(*ast.ReturnStmt); ok && len(ret.Results) == 1 {
					rescueCanonTarget = evalUint(ret.Results[0], vals, map[string]bool{})
				}
			}
		}
		return true
	})
	if rescueCanonTarget == 0 {
		panic("failed to extract GhostCanonicalScheme target")
	}

	sigSizesFn := funcs["signatureVerifySizes"]
	if sigSizesFn == nil {
		panic("missing signatureVerifySizes")
	}
	var sigVerifyAccepted []uint64
	ast.Inspect(sigSizesFn.Body, func(n ast.Node) bool {
		cc, ok := n.(*ast.CaseClause)
		if !ok || cc.List == nil {
			return true
		}
		if strings.Contains(text(cc), ", true") {
			for _, e := range cc.List {
				sigVerifyAccepted = append(sigVerifyAccepted, evalUint(e, vals, map[string]bool{}))
			}
		}
		return true
	})

	// 5. Inspect callStatementChecker (core/vm/statement_checker.go) for gas-first
	// and fail-closed panic/unsupported handling.
	checkerFn := funcs["*EVM.callStatementChecker"]
	if checkerFn == nil {
		panic("missing callStatementChecker")
	}
	gasChargeIdx, verifyCallIdx := -1, -1
	panicBranchFailClosed := false
	panicStickyGuard := false
	panicZeroGasLeft := false
	panicEmptyReturn := false
	unverifiableSentinels := 0
	var panicCaseSummary string
	for idx, stmt := range checkerFn.Body.List {
		s := text(stmt)
		if strings.Contains(s, "StatementCheckerGas(len(input))") && gasChargeIdx == -1 {
			gasChargeIdx = idx
		}
		if strings.Contains(s, "ghostpriv.VerifyPreimage(") && verifyCallIdx == -1 {
			verifyCallIdx = idx
		}
		sw, ok := stmt.(*ast.SwitchStmt)
		if !ok {
			continue
		}
		for _, c := range sw.Body.List {
			cc, ok := c.(*ast.CaseClause)
			if !ok || cc.List == nil {
				continue
			}
			var conds []string
			hasNoVerifier, hasUnsupported, hasPanic := false, false, false
			for _, e := range cc.List {
				cs := text(e)
				conds = append(conds, cs)
				if strings.Contains(cs, "ghostpriv.ErrNoVerifier") {
					hasNoVerifier = true
				}
				if strings.Contains(cs, "ghostpriv.ErrStatementUnsupported") {
					hasUnsupported = true
				}
				if strings.Contains(cs, "ghostpriv.ErrVerifierPanic") {
					hasPanic = true
				}
			}
			if !hasPanic {
				continue
			}
			panicCaseSummary = strings.Join(conds, ", ")
			if hasNoVerifier && hasUnsupported && hasPanic {
				unverifiableSentinels = len(cc.List)
			}
			for _, bs := range cc.Body {
				if ifs, ok := bs.(*ast.IfStmt); ok {
					if text(ifs.Cond) == "evm.unverifiable == nil" && strings.Contains(text(ifs.Body), "ErrStatementUnverifiable") {
						panicStickyGuard = true
					}
				}
				if ret, ok := bs.(*ast.ReturnStmt); ok && len(ret.Results) == 3 {
					if text(ret.Results[0]) == "nil" {
						panicEmptyReturn = true
					}
					if text(ret.Results[1]) == "0" {
						panicZeroGasLeft = true
					}
					if text(ret.Results[2]) == "ErrExecutionReverted" {
						panicBranchFailClosed = true
					}
				}
			}
		}
	}
	checkerGasBeforeVerify := gasChargeIdx >= 0 && verifyCallIdx > gasChargeIdx

	// 6. Inspect VerifyPreimage (core/ghostpriv/preimage.go) for panic wrapping.
	preimageFn := funcs["VerifyPreimage"]
	if preimageFn == nil {
		panic("missing VerifyPreimage")
	}
	preimageWrapsPanic := false
	ast.Inspect(preimageFn.Body, func(n ast.Node) bool {
		ifs, ok := n.(*ast.IfStmt)
		if !ok {
			return true
		}
		cond := text(ifs.Cond)
		body := text(ifs.Body)
		if strings.Contains(cond, "ErrVerifierPanic") && strings.Contains(cond, `"verifier panicked"`) &&
			strings.Contains(body, "return fmt.Errorf") && strings.Contains(body, "ErrVerifierPanic") {
			preimageWrapsPanic = true
		}
		return true
	})

	fmt.Println("-- Projected from selected node AST by project.go.")
	fmt.Printf("-- Statement checker fail-closed case: %s\n", panicCaseSummary)
	fmt.Println("namespace Ghost.TxGate")
	fmt.Println()

	// Transaction type bytes.
	for _, name := range []string{
		"LegacyTxType", "AccessListTxType", "DynamicFeeTxType", "BlobTxType", "setCodeTxType",
		"GhostRevealTxType", "GhostDataRevealTxType", "GhostAccountTxType",
		"GhostPolicyRevealTxType", "GhostPolicyActionTxType", "GhostBundleTxType",
		"GhostPublicRootTxType", "GhostBindingTxType", "GhostDirectRevealTxType",
	} {
		outName := name
		if name == "setCodeTxType" {
			outName = "SetCodeTxType"
		}
		fmt.Printf("def node%s : Nat := 0x%02x\n", outName, u(name))
	}
	fmt.Printf("def nodeAdmittedTxTypes : List Nat := %s\n", hexList(admittedTypes))
	fmt.Printf("def nodeSecp256k1TxTypes : List Nat := %s\n", hexList(secpTypes))
	fmt.Printf("def nodeRevealTxTypes : List Nat := %s\n", hexList(revealTypes))
	fmt.Printf("def nodeDecodedTypedTxTypes : List Nat := %s\n", hexList(decodedTypes))
	fmt.Printf("def nodeCheckTxTypeDefaultRefuses : Bool := %t\n", checkDefaultRefuses)
	fmt.Println()

	// Account schemes, sizes, gas, tags.
	for _, name := range []string{
		"GhostSchemeMLDSA44", "GhostSchemeSLHDSA", "GhostSchemeMLDSA44Rescue", "GhostSchemeSLHDSARescue",
	} {
		fmt.Printf("def node%s : Nat := 0x%04x\n", name, u(name))
	}
	fmt.Printf("def nodeAccountSchemes : List Nat := %s\n", hex16List(accountSchemes))
	fmt.Printf("def nodeRescueCanonicalTarget : Nat := 0x%04x\n", rescueCanonTarget)
	for _, name := range []string{
		"GhostMLDSA44PublicKeySize", "GhostMLDSA44SignatureSize",
		"GhostSLHDSAPublicKeySize", "GhostSLHDSASignatureSize",
		"GhostRescuePublicKeySize",
		"AccountTxSigByteGas", "AccountTxVerifyGasMLDSA44", "AccountTxVerifyGasSLHDSA", "SigVerifyWordGas",
	} {
		fmt.Printf("def node%s : Nat := %d\n", name, u(name))
	}
	for _, name := range []string{
		"GhostAccountAddressTag", "GhostAccountTxTag", "GhostAccountTxContext",
		"GhostAccountKeyTag", "GhostBindingTxTag", "SignatureVerifyTxContextPrefix",
		"TagRevealBinding", "TagRevealBindingV1",
	} {
		fmt.Printf("def node%s : List Nat := %s\n", name, byteList(str(name)))
	}
	fmt.Printf("def nodeGhostSystemPrefix : List Nat := %s\n", byteList(str("ghostSystemPrefix")))
	fmt.Println()

	// 0x50 reveal v1 vs v2 layout and gas.
	for _, name := range []string{
		"GhostRevealV1PayloadSize", "GhostRevealV1EnvelopeSize", "GhostRevealV1Gas",
		"GhostRevealPayloadSize", "GhostRevealEnvelopeSize", "GhostRevealGas",
		"RevealNoteSize", "NoteSize", "LookupTagSize", "ProofSize", "offProof",
		"RevealVersionV1", "RevealVersion",
	} {
		outName := name
		if name == "offProof" {
			outName = "RevealHeadSize"
		}
		fmt.Printf("def node%s : Nat := %d\n", outName, u(name))
	}
	fmt.Println()

	// Precompile and native addresses, statement checker, policy factory.
	for _, name := range []string{
		"SignatureVerifyAddress", "EscrowNativeAddress", "StatementCheckerAddress", "PolicyFactoryAddress",
		"PolicyRegistryAccount", "EscrowAccount", "ActionCallerAddress",
		"CommitEntryAddress", "PrivTotalsAccount", "DataCommitEntryAddress", "GhostKeyRegistryAccount",
	} {
		fmt.Printf("def node%s : Nat := %s\n", name, parseAddressExpr(vals[name]))
	}
	fmt.Printf("def nodeSigVerifyAcceptedSchemes : List Nat := %s\n", hex16List(sigVerifyAccepted))
	for _, name := range []string{
		"StatementPreimage", "PreimageVersion", "PurposePreimage",
		"PreimageContextSize", "ActionProofSize", "PreimageInputSize",
		"PreimageVerifyGas", "StatementCheckerWordGas", "PolicyRegistryGas",
	} {
		fmt.Printf("def node%s : Nat := %d\n", name, u(name))
	}
	fmt.Printf("def nodeCheckerGasBeforeVerify : Bool := %t\n", checkerGasBeforeVerify)
	fmt.Printf("def nodePanicBranchFailClosed : Bool := %t\n", panicBranchFailClosed)
	fmt.Printf("def nodePanicStickyGuard : Bool := %t\n", panicStickyGuard)
	fmt.Printf("def nodePanicZeroGasLeft : Bool := %t\n", panicZeroGasLeft)
	fmt.Printf("def nodePanicEmptyReturn : Bool := %t\n", panicEmptyReturn)
	fmt.Printf("def nodePreimageWrapsPanic : Bool := %t\n", preimageWrapsPanic)
	fmt.Printf("def nodeUnverifiableSentinels : Nat := %d\n", unverifiableSentinels)
	fmt.Println()

	// Frozen and constructor opcodes.
	fmt.Printf("def nodeFrozenOpcodes : List Nat := %s\n", hexList(opcodeList(vals["FrozenOpcodes"], vals)))
	fmt.Printf("def nodeConstructorOpcodes : List Nat := %s\n", hexList(opcodeList(vals["ConstructorOpcodes"], vals)))
	for _, name := range []string{"CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2", "SELFDESTRUCT"} {
		fmt.Printf("def code%s : Nat := 0x%02x\n", name, u(name))
	}
	fmt.Println()
	fmt.Println("end Ghost.TxGate")
}
