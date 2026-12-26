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
	"math"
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

type declKey struct{ pkg, name string }

// Projection outputs requested by bare name must have a unique source.
func unique[T any](decls map[declKey]T, name string) (string, T) {
	var pkg string
	var value T
	for key, decl := range decls {
		if key.name != name {
			continue
		}
		if pkg != "" {
			panic("ambiguous declaration " + name)
		}
		pkg, value = key.pkg, decl
	}
	if pkg == "" {
		panic("missing declaration " + name)
	}
	return pkg, value
}

type values map[declKey]ast.Expr

func (vals values) evalUint(expr ast.Expr, pkg string, seen map[declKey]bool) uint64 {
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
	case *ast.Ident, *ast.SelectorExpr:
		key := declKey{pkg, text(e)}
		if sel, ok := e.(*ast.SelectorExpr); ok {
			key = declKey{text(sel.X), sel.Sel.Name}
		}
		if seen[key] {
			panic("cyclic const " + text(e))
		}
		rhs, ok := vals[key]
		if !ok {
			panic("unknown const " + text(e))
		}
		seen[key] = true
		v := vals.evalUint(rhs, key.pkg, seen)
		delete(seen, key)
		return v
	case *ast.BinaryExpr:
		l := vals.evalUint(e.X, pkg, seen)
		r := vals.evalUint(e.Y, pkg, seen)
		switch e.Op {
		case token.ADD:
			if l > math.MaxUint64-r {
				panic("out of range: " + text(e))
			}
			return l + r
		case token.SUB:
			if l < r {
				panic("out of range: " + text(e))
			}
			return l - r
		case token.MUL:
			if r != 0 && l > math.MaxUint64/r {
				panic("out of range: " + text(e))
			}
			return l * r
		default:
			panic("unsupported binary op " + e.Op.String())
		}
	case *ast.ParenExpr:
		return vals.evalUint(e.X, pkg, seen)
	default:
		panic("unsupported uint expr " + text(expr))
	}
}

func (vals values) evalString(expr ast.Expr, pkg string) string {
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
		rhs, ok := vals[declKey{pkg, e.Name}]
		if !ok {
			panic("unknown string const " + e.Name)
		}
		return vals.evalString(rhs, pkg)
	case *ast.CallExpr:
		if text(e.Fun) == "[]byte" && len(e.Args) == 1 {
			return vals.evalString(e.Args[0], pkg)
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

func collectDecls(files []*ast.File) (values, map[declKey]*ast.FuncDecl) {
	vals := values{}
	funcs := map[declKey]*ast.FuncDecl{}
	for _, f := range files {
		pkg := f.Name.Name
		for _, d := range f.Decls {
			switch decl := d.(type) {
			case *ast.GenDecl:
				for _, spec := range decl.Specs {
					vs, ok := spec.(*ast.ValueSpec)
					if !ok || len(vs.Names) != 1 || len(vs.Values) != 1 {
						continue
					}
					name := vs.Names[0].Name
					if name == "_" {
						continue
					}
					key := declKey{pkg, name}
					if vals[key] != nil {
						panic("duplicate declaration " + name)
					}
					vals[key] = vs.Values[0]
				}
			case *ast.FuncDecl:
				name := decl.Name.Name
				if name == "init" || name == "_" {
					continue
				}
				if decl.Recv != nil {
					name = text(decl.Recv.List[0].Type) + "." + name
				}
				key := declKey{pkg, name}
				if funcs[key] != nil {
					panic("duplicate function " + name)
				}
				funcs[key] = decl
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

func opcodeList(name string, vals values) []uint64 {
	pkg, expr := unique(vals, name)
	lit, ok := expr.(*ast.CompositeLit)
	if !ok {
		panic("expected composite literal for opcode list")
	}
	out := make([]uint64, 0, len(lit.Elts))
	for _, elt := range lit.Elts {
		out = append(out, vals.evalUint(elt, pkg, map[declKey]bool{}))
	}
	return out
}

// projectSelector checks the exact full-table and point update forms,
// then reads the registration keys and feature checks from the common
// visitor. The base implementations are opaque values indexed by address.
func projectSelector(root string) {
	vals, funcs := collectDecls([]*ast.File{parse(root, "core/vm/contracts.go"), parse(root, "core/vm/evm.go")})
	require := func(ok bool, what string) {
		if !ok {
			panic("unexpected selector AST: " + what)
		}
	}
	body := func(name string) *ast.BlockStmt {
		fn := funcs[declKey{"vm", name}]
		require(fn != nil && fn.Body != nil, name)
		return fn.Body
	}
	expect := func(n ast.Node, want string) {
		got := strings.Join(strings.Fields(text(n)), " ")
		require(got == strings.Join(strings.Fields(want), " "), got)
	}
	expect(body("PrecompiledContractsForConfig"), `{
		precompileds := maps.Clone(basePrecompiledContracts)
		forEachOptionalPrecompile(config, bn, bt, func(a common.Address, p PrecompiledContract) {
			precompileds[a] = p
		})
		return precompileds
	}`)
	expect(body("*EVM.ChainConfig"), "{ return evm.chainConfig }")
	expect(body("*EVM.precompile"), `{
		p, ok := basePrecompiledContracts[addr]
		forEachOptionalPrecompile(evm.ChainConfig(), evm.Context.BlockNumber, &evm.Context.Time, func(a common.Address, c PrecompiledContract) {
			if a == addr { p, ok = c, true }
		})
		return p, ok
	}`)
	expect(body("*EVM.ActivePrecompiles"), `{
		p := PrecompiledContractsForConfig(evm.chainConfig, evm.Context.BlockNumber, &evm.Context.Time)
		addresses := []common.Address{}
		for k := range p { addresses = append(addresses, k) }
		return addresses
	}`)
	key := func(expr ast.Expr) string {
		value := text(expr)
		m := regexp.MustCompile(`^common\.BytesToAddress\(\[\]byte\{(0x[0-9a-fA-F]{2}|[0-9]+)\}\)$`).FindStringSubmatch(value)
		require(m != nil, value)
		n, err := strconv.ParseUint(m[1], 0, 8)
		require(err == nil, value)
		return strconv.FormatUint(n, 10)
	}
	lit, ok := vals[declKey{"vm", "basePrecompiledContracts"}].(*ast.CompositeLit)
	require(ok, "base literal")
	expect(lit.Type, "map[common.Address]PrecompiledContract")
	var base []string
	for _, elt := range lit.Elts {
		pair, ok := elt.(*ast.KeyValueExpr)
		require(ok, "base entry")
		if text(pair.Key) == "SignatureVerifyAddress" {
			base = append(base, "nodeSignatureVerifyAddress")
		} else {
			base = append(base, key(pair.Key))
		}
	}
	visitor := body("forEachOptionalPrecompile").List
	require(len(visitor) == 2, "visitor length")
	rule := func(n ast.Expr) string {
		m := regexp.MustCompile(`^config\.IsEnabled\(config\.GetEIP([1-9][0-9]*)Transition, bn\)$`).FindStringSubmatch(text(n))
		require(m != nil, text(n))
		return m[1]
	}
	branch := func(st ast.Stmt) (string, string, ast.Expr) {
		g, ok := st.(*ast.IfStmt)
		require(ok && g.Init == nil && g.Else == nil && len(g.Body.List) == 1, "guard")
		stmt, ok := g.Body.List[0].(*ast.ExprStmt)
		require(ok, "visitor statement")
		call, ok := stmt.X.(*ast.CallExpr)
		require(ok && len(call.Args) == 2 && !call.Ellipsis.IsValid(), "registration")
		expect(call.Fun, "add")
		return rule(g.Cond), key(call.Args[0]), call.Args[1]
	}
	enable, modAddr, mod := branch(visitor[0])
	activate, blakeAddr, blake := branch(visitor[1])
	expect(blake, "&blake2F{}")
	address, ok := mod.(*ast.UnaryExpr)
	require(ok && address.Op == token.AND, "modular contract")
	m, ok := address.X.(*ast.CompositeLit)
	require(ok && len(m.Elts) == 1, "modular registration")
	expect(m.Type, "bigModExp")
	field, ok := m.Elts[0].(*ast.KeyValueExpr)
	require(ok, "modular field")
	expect(field.Key, "eip2565")
	price := rule(field.Value)

	fmt.Printf(`-- Generated from the selected VM registration and lookup AST.
import TxGateLayout

namespace Ghost.TxGate

inductive SelectedContract where
  | base (address : Nat)
  | modExp (repriced : Bool)
  | blake
deriving DecidableEq, Repr

def nodeBaseAddresses : List Nat := [%s]

def nodeSelectorCalls (answer : Nat → Bool) : List Nat :=
  [%s] ++ (if answer %s then [%s] else []) ++ [%s]

def nodeOptionalEntries (answer : Nat → Bool) : List (Nat × SelectedContract) :=
  (if answer %s then [(%s, .modExp (answer %s))] else []) ++
  (if answer %s then [(%s, .blake)] else [])

def nodeFullRegistration {α : Type} (base : Nat → Option α) (entries : List (Nat × α)) :
    Nat → Option α :=
  entries.foldl (fun table entry q => if q = entry.1 then some entry.2 else table q) base

def nodePointRegistration {α : Type} (base : Nat → Option α) (entries : List (Nat × α))
    (q : Nat) : Option α :=
  entries.foldl (fun hit entry => if entry.1 = q then some entry.2 else hit) (base q)

end Ghost.TxGate
`, strings.Join(base, ", "), enable, enable, price, activate, enable, modAddr, price, activate, blakeAddr)
}

func main() {
	if len(os.Args) == 3 && os.Args[2] == "--selector" {
		projectSelector(os.Args[1])
		return
	}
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
		pkg, rhs := unique(vals, name)
		return vals.evalUint(rhs, pkg, map[declKey]bool{})
	}
	str := func(name string) string {
		pkg, rhs := unique(vals, name)
		return vals.evalString(rhs, pkg)
	}

	// 1. Extract CheckTxType switch arms from core/types/transaction_signing.go.
	checkTxPkg, checkTxFn := unique(funcs, "CheckTxType")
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
					admittedTypes = append(admittedTypes, vals.evalUint(e, checkTxPkg, map[declKey]bool{}))
				}
			case strings.Contains(bodyText, "ErrSecp256k1TxType"):
				for _, e := range cc.List {
					secpTypes = append(secpTypes, vals.evalUint(e, checkTxPkg, map[declKey]bool{}))
				}
			}
		}
		return false
	})
	if len(admittedTypes) == 0 || len(secpTypes) == 0 {
		panic("failed to extract CheckTxType cases")
	}

	// 2. Extract IsGhostReveal switch arm from core/types/tx_ghost_private.go.
	isRevealPkg, isRevealFn := unique(funcs, "*Transaction.IsGhostReveal")
	var revealTypes []uint64
	ast.Inspect(isRevealFn.Body, func(n ast.Node) bool {
		cc, ok := n.(*ast.CaseClause)
		if !ok || cc.List == nil {
			return true
		}
		if strings.Contains(text(cc), "return true") {
			for _, e := range cc.List {
				revealTypes = append(revealTypes, vals.evalUint(e, isRevealPkg, map[declKey]bool{}))
			}
		}
		return true
	})

	// 3. Extract decodeTyped switch arms from core/types/transaction.go.
	decodeTypedPkg, decodeTypedFn := unique(funcs, "*Transaction.decodeTyped")
	var decodedTypes []uint64
	ast.Inspect(decodeTypedFn.Body, func(n ast.Node) bool {
		cc, ok := n.(*ast.CaseClause)
		if !ok || cc.List == nil {
			return true
		}
		for _, e := range cc.List {
			decodedTypes = append(decodedTypes, vals.evalUint(e, decodeTypedPkg, map[declKey]bool{}))
		}
		return true
	})

	// 4. Extract accepted schemes from ghostSchemeSizes, GhostCanonicalScheme,
	// and signatureVerifySizes.
	schemeSizesPkg, schemeSizesFn := unique(funcs, "ghostSchemeSizes")
	var accountSchemes []uint64
	ast.Inspect(schemeSizesFn.Body, func(n ast.Node) bool {
		cc, ok := n.(*ast.CaseClause)
		if !ok || cc.List == nil {
			return true
		}
		if strings.Contains(text(cc), ", true") {
			for _, e := range cc.List {
				accountSchemes = append(accountSchemes, vals.evalUint(e, schemeSizesPkg, map[declKey]bool{}))
			}
		}
		return true
	})

	canonPkg, canonFn := unique(funcs, "GhostCanonicalScheme")
	var rescueCanonTarget uint64
	ast.Inspect(canonFn.Body, func(n ast.Node) bool {
		ifs, ok := n.(*ast.IfStmt)
		if !ok {
			return true
		}
		if strings.Contains(text(ifs.Cond), "GhostSchemeSLHDSARescue") {
			for _, bs := range ifs.Body.List {
				if ret, ok := bs.(*ast.ReturnStmt); ok && len(ret.Results) == 1 {
					rescueCanonTarget = vals.evalUint(ret.Results[0], canonPkg, map[declKey]bool{})
				}
			}
		}
		return true
	})
	if rescueCanonTarget == 0 {
		panic("failed to extract GhostCanonicalScheme target")
	}

	sigSizesPkg, sigSizesFn := unique(funcs, "signatureVerifySizes")
	var sigVerifyAccepted []uint64
	ast.Inspect(sigSizesFn.Body, func(n ast.Node) bool {
		cc, ok := n.(*ast.CaseClause)
		if !ok || cc.List == nil {
			return true
		}
		if strings.Contains(text(cc), ", true") {
			for _, e := range cc.List {
				sigVerifyAccepted = append(sigVerifyAccepted, vals.evalUint(e, sigSizesPkg, map[declKey]bool{}))
			}
		}
		return true
	})

	// 5. Inspect callStatementChecker (core/vm/statement_checker.go) for gas-first
	// and fail-closed panic/unsupported handling.
	_, checkerFn := unique(funcs, "*EVM.callStatementChecker")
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
	_, preimageFn := unique(funcs, "VerifyPreimage")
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
		_, expr := unique(vals, name)
		fmt.Printf("def node%s : Nat := %s\n", name, parseAddressExpr(expr))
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
	fmt.Printf("def nodeFrozenOpcodes : List Nat := %s\n", hexList(opcodeList("FrozenOpcodes", vals)))
	fmt.Printf("def nodeConstructorOpcodes : List Nat := %s\n", hexList(opcodeList("ConstructorOpcodes", vals)))
	for _, name := range []string{"CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2", "SELFDESTRUCT"} {
		fmt.Printf("def code%s : Nat := 0x%02x\n", name, u(name))
	}
	fmt.Println()
	fmt.Println("end Ghost.TxGate")
}
