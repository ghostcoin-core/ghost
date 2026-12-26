// Emit the transaction pool type codes, capacity limits, gas bounds, and
// verified AST invariants from the selected node source. Pure Go stdlib.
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
	"strconv"
	"strings"
)

func parseGo(root, rel string) *ast.File {
	path := filepath.Join(root, rel)
	f, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	if err != nil {
		panic("parse " + rel + ": " + err.Error())
	}
	return f
}

func text(n ast.Node) string {
	var out bytes.Buffer
	if err := format.Node(&out, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(out.String()), " ")
}

func findFunc(f *ast.File, recv, name string) *ast.FuncDecl {
	for _, decl := range f.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != name {
			continue
		}
		if recv == "" && fn.Recv == nil {
			return fn
		}
		if recv != "" && fn.Recv != nil && len(fn.Recv.List) == 1 && text(fn.Recv.List[0].Type) == recv {
			return fn
		}
	}
	panic(fmt.Sprintf("missing func (%s) %s", recv, name))
}

func assertContains(haystack, needle, label string) {
	if !strings.Contains(haystack, needle) {
		panic(fmt.Sprintf("AST check failed (%s): missing %q in:\n%s", label, needle, haystack))
	}
}

func assertOrder(haystack, first, second, label string) {
	i := strings.Index(haystack, first)
	j := strings.Index(haystack, second)
	if i < 0 || j < 0 || i >= j {
		panic(fmt.Sprintf("AST order check failed (%s): %q (%d) must precede %q (%d)", label, first, i, second, j))
	}
}

func evalUint(expr ast.Expr, pkg string, env map[string]uint64) (uint64, bool) {
	switch e := expr.(type) {
	case *ast.BasicLit:
		if e.Kind != token.INT {
			return 0, false
		}
		clean := strings.ReplaceAll(e.Value, "_", "")
		v, err := strconv.ParseUint(clean, 0, 64)
		if err != nil {
			return 0, false
		}
		return v, true
	case *ast.Ident:
		v, ok := env[pkg+"."+e.Name]
		return v, ok
	case *ast.SelectorExpr:
		if v, ok := env[text(e)]; ok {
			return v, true
		}
		return 0, false
	case *ast.ParenExpr:
		return evalUint(e.X, pkg, env)
	case *ast.CallExpr:
		if len(e.Args) == 1 {
			if id, ok := e.Fun.(*ast.Ident); ok && (id.Name == "uint64" || id.Name == "uint32" || id.Name == "uint16" || id.Name == "int" || id.Name == "byte") {
				return evalUint(e.Args[0], pkg, env)
			}
		}
		return 0, false
	case *ast.BinaryExpr:
		x, okx := evalUint(e.X, pkg, env)
		y, oky := evalUint(e.Y, pkg, env)
		if !okx || !oky {
			return 0, false
		}
		switch e.Op {
		case token.ADD:
			if x > math.MaxUint64-y {
				return 0, false
			}
			return x + y, true
		case token.SUB:
			if x < y {
				return 0, false
			}
			return x - y, true
		case token.MUL:
			if y != 0 && x > math.MaxUint64/y {
				return 0, false
			}
			return x * y, true
		case token.QUO:
			if y == 0 {
				return 0, false
			}
			return x / y, true
		}
	}
	return 0, false
}

func collectConsts(files []*ast.File, env map[string]uint64) {
	// Resolve in multiple passes so cross-file constant references settle cleanly.
	for pass := 0; pass < 8; pass++ {
		changed := false
		for _, f := range files {
			for _, decl := range f.Decls {
				gd, ok := decl.(*ast.GenDecl)
				if !ok || gd.Tok != token.CONST {
					continue
				}
				for _, spec := range gd.Specs {
					vs, ok := spec.(*ast.ValueSpec)
					if !ok || len(vs.Names) != len(vs.Values) {
						continue
					}
					for i, ident := range vs.Names {
						key := f.Name.Name + "." + ident.Name
						if _, exists := env[key]; exists {
							continue
						}
						if v, ok := evalUint(vs.Values[i], f.Name.Name, env); ok {
							env[key] = v
							changed = true
						}
					}
				}
			}
		}
		if !changed {
			break
		}
	}
}

func extractDefaultConfig(f *ast.File, env map[string]uint64) map[string]uint64 {
	out := map[string]uint64{}
	for _, decl := range f.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			continue
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok || len(vs.Names) != 1 || vs.Names[0].Name != "DefaultConfig" || len(vs.Values) != 1 {
				continue
			}
			lit, ok := vs.Values[0].(*ast.CompositeLit)
			if !ok {
				panic("DefaultConfig is not a composite literal")
			}
			for _, elt := range lit.Elts {
				kv, ok := elt.(*ast.KeyValueExpr)
				if !ok {
					continue
				}
				key := text(kv.Key)
				if v, ok := evalUint(kv.Value, f.Name.Name, env); ok {
					out[key] = v
				}
			}
		}
	}
	return out
}

func switchCaseNames(fn *ast.FuncDecl) [][]string {
	var groups [][]string
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		sw, ok := n.(*ast.SwitchStmt)
		if !ok {
			return true
		}
		for _, stmt := range sw.Body.List {
			cc, ok := stmt.(*ast.CaseClause)
			if !ok || len(cc.List) == 0 {
				continue
			}
			var arm []string
			for _, expr := range cc.List {
				arm = append(arm, text(expr))
			}
			groups = append(groups, arm)
		}
		return false
	})
	return groups
}

func mustConst(env map[string]uint64, name string) uint64 {
	var v uint64
	found := false
	for key, value := range env {
		_, ident, _ := strings.Cut(key, ".")
		if ident == name {
			if found {
				panic("ambiguous constant: " + name)
			}
			v, found = value, true
		}
	}
	if !found {
		panic("missing constant: " + name)
	}
	return v
}

func mustSliceEq(got, want []string, label string) {
	if strings.Join(got, ",") != strings.Join(want, ",") {
		panic(fmt.Sprintf("AST arm mismatch (%s): got %v, want %v", label, got, want))
	}
}

func main() {
	if len(os.Args) != 2 {
		panic("expected selected node directory")
	}
	root := os.Args[1]

	fTx := parseGo(root, "core/types/transaction.go")
	fSign := parseGo(root, "core/types/transaction_signing.go")
	fPriv := parseGo(root, "core/types/tx_ghost_private.go")
	fAcc := parseGo(root, "core/types/tx_ghost_account.go")
	fPol := parseGo(root, "core/types/tx_ghost_policy.go")
	fAct := parseGo(root, "core/types/tx_ghost_action.go")
	fBun := parseGo(root, "core/types/tx_ghost_bundle.go")
	fRoot := parseGo(root, "core/types/tx_ghost_public_root.go")
	fDir := parseGo(root, "core/types/tx_ghost_direct_reveal.go")
	fProto := parseGo(root, "params/vars/protocol_params.go")
	fAccParams := parseGo(root, "params/ghost/accounttx.go")
	fGasParams := parseGo(root, "params/ghost/gaslimit.go")
	fProofParams := parseGo(root, "params/ghost/proofadmit.go")
	fPreimage := parseGo(root, "core/ghostpriv/preimage.go")
	fPubRoot := parseGo(root, "core/ghostpriv/publicroot.go")
	fPolAct := parseGo(root, "core/ghostpriv/policy_action.go")
	fStateTrans := parseGo(root, "core/state_transition.go")
	fTxPool := parseGo(root, "core/txpool/txpool.go")
	fVal := parseGo(root, "core/txpool/validation.go")
	fProofCheck := parseGo(root, "core/txpool/proofcheck.go")
	fSigCheck := parseGo(root, "core/txpool/sigcheck.go")
	fGhostPool := parseGo(root, "core/txpool/ghostpool/ghostpool.go")
	fLegacyPool := parseGo(root, "core/txpool/legacypool/legacypool.go")
	fLegacyList := parseGo(root, "core/txpool/legacypool/list.go")
	fBlobPool := parseGo(root, "core/txpool/blobpool/blobpool.go")
	fBackend := parseGo(root, "eth/backend.go")

	env := map[string]uint64{
		"common.AddressLength": 20,
		"common.HashLength":    32,
	}
	allFiles := []*ast.File{
		fTx, fSign, fPriv, fAcc, fPol, fAct, fBun, fRoot, fDir,
		fProto, fAccParams, fGasParams, fProofParams,
		fPreimage, fPubRoot, fPolAct,
		fGhostPool, fLegacyPool,
	}
	collectConsts(allFiles, env)
	legacyCfg := extractDefaultConfig(fLegacyPool, env)

	// Verify AST routing and type-check invariants.
	checkTypeArms := switchCaseNames(findFunc(fSign, "", "CheckTxType"))
	if len(checkTypeArms) != 2 {
		panic("unexpected CheckTxType switch arms")
	}
	mustSliceEq(checkTypeArms[0], []string{
		"GhostRevealTxType", "GhostDataRevealTxType", "GhostAccountTxType",
		"GhostPolicyRevealTxType", "GhostPolicyActionTxType", "GhostBundleTxType",
		"GhostPublicRootTxType", "GhostBindingTxType",
	}, "CheckTxType accepted")
	mustSliceEq(checkTypeArms[1], []string{
		"LegacyTxType", "AccessListTxType", "DynamicFeeTxType", "BlobTxType", "setCodeTxType",
	}, "CheckTxType secp256k1")

	isRevealArms := switchCaseNames(findFunc(fPriv, "*Transaction", "IsGhostReveal"))
	if len(isRevealArms) != 1 {
		panic("unexpected IsGhostReveal switch arms")
	}
	mustSliceEq(isRevealArms[0], []string{
		"GhostRevealTxType", "GhostDataRevealTxType", "GhostPolicyRevealTxType", "GhostPolicyActionTxType",
	}, "IsGhostReveal")

	emptyTxArms := switchCaseNames(findFunc(fTxPool, "", "emptyTxOfType"))
	var flatEmpty []string
	for _, g := range emptyTxArms {
		flatEmpty = append(flatEmpty, g...)
	}
	mustSliceEq(flatEmpty, []string{
		"types.LegacyTxType", "types.AccessListTxType", "types.DynamicFeeTxType",
		"types.GhostRevealTxType", "types.GhostDataRevealTxType", "types.GhostAccountTxType",
		"types.GhostPolicyRevealTxType", "types.GhostPolicyActionTxType", "types.GhostBundleTxType",
	}, "emptyTxOfType")

	txPoolAddBody := text(findFunc(fTxPool, "*TxPool", "Add").Body)
	assertContains(txPoolAddBody, "if subpool.Filter(tx) { txsets[j] = append(txsets[j], tx) splits[i] = j break }", "TxPool.Add filter")
	assertContains(txPoolAddBody, "if split == -1 { errs[i] = core.ErrTxTypeNotSupported continue }", "TxPool.Add unsupported")

	legacyFilterBody := text(findFunc(fLegacyPool, "*LegacyPool", "Filter").Body)
	assertContains(legacyFilterBody, "return tx.Type() == types.GhostAccountTxType && pool.ghostAccounts", "LegacyPool.Filter")

	blobFilterBody := text(findFunc(fBlobPool, "*BlobPool", "Filter").Body)
	assertContains(blobFilterBody, "return false", "BlobPool.Filter")

	ghostFilterBody := text(findFunc(fGhostPool, "*Pool", "Filter").Body)
	assertContains(ghostFilterBody, "case types.GhostBundleTxType, types.GhostPublicRootTxType: return true", "ghostpool.Filter")
	assertContains(ghostFilterBody, "return tx.IsGhostReveal()", "ghostpool.Filter reveals")

	backendBody := text(findFunc(fBackend, "", "New").Body)
	assertContains(backendBody, "[]txpool.SubPool{legacyPool, ghostPool}", "eth.New subpool wiring")

	valBody := text(findFunc(fVal, "", "ValidateTransaction").Body)
	assertOrder(valBody,
		"if err := types.CheckTxType(tx); err != nil",
		"if tx.Type() != types.GhostAccountTxType || !opts.AcceptGhostAccount",
		"ValidateTransaction type order")
	assertOrder(valBody,
		"if tx.Type() != types.GhostAccountTxType || !opts.AcceptGhostAccount",
		"if tx.Size() > opts.MaxSize",
		"ValidateTransaction type before size")

	// Verify AST binding-gas and public-root admission invariants.
	bindingGasBody := text(findFunc(fStateTrans, "", "GhostBindingExtraIntrinsicGas").Body)
	assertContains(bindingGasBody, "return ghost.AccountTxSigByteGas * uint64(2+pubKey), nil", "GhostBindingExtraIntrinsicGas")

	minBindBody := text(findFunc(fGhostPool, "", "minBindingTxGas").Body)
	assertContains(minBindBody, "for _, scheme := range []uint16{types.GhostSchemeMLDSA44, types.GhostSchemeMLDSA44Rescue}", "minBindingTxGas schemes")
	assertContains(minBindBody, "extra, err := core.GhostBindingExtraIntrinsicGas(scheme)", "minBindingTxGas formula")
	assertContains(minBindBody, "gas := vars.TxGas + extra", "minBindingTxGas total")

	admitRootBody := text(findFunc(fGhostPool, "*Pool", "admitPublicRoot").Body)
	assertOrder(admitRootBody,
		"if most := p.head.GasLimit / minBindingTxGas(); uint64(len(root.Bindings)) > most",
		"for i, listed := range root.Bindings",
		"admitPublicRoot count before state reads")

	addRootBody := text(findFunc(fGhostPool, "*Pool", "addPublicRoot").Body)
	assertContains(addRootBody, "if err == nil { err = fmt.Errorf(\"%w: %x\", ErrPublicRootNotPooled, hash) }", "addPublicRoot never pooled")
	if strings.Contains(addRootBody, "p.insert(") {
		panic("addPublicRoot must never call p.insert")
	}

	decodeRoot := text(findFunc(fPubRoot, "", "DecodePublicRoot").Body)
	assertContains(decodeRoot, "r, err := decodePublicRoot(envelope)", "public decoder delegation")
	decodeRootBody := text(findFunc(fPubRoot, "", "decodePublicRoot").Body)
	assertContains(decodeRootBody, "if n < 1", "DecodePublicRoot rejects zero bindings")

	verifyRoot := text(findFunc(fPubRoot, "", "VerifyPublicRoot").Body)
	assertContains(verifyRoot, "return verifyPublicRoot(verifier, in, proof, copyRootProof)", "public verifier delegation")
	verifyRootBody := text(findFunc(fPubRoot, "", "verifyPublicRoot").Body)
	assertContains(verifyRootBody, "rv, ok := verifier.(PublicRootVerifier)", "VerifyPublicRoot interface check")
	assertContains(verifyRootBody, "ErrPublicRootUnsupported", "VerifyPublicRoot unsupported error")

	// Verify AST marker reservation order (marker reserved only after proof verification).
	addRevealBody := text(findFunc(fGhostPool, "*Pool", "addReveal").Body)
	assertOrder(addRevealBody, "p.validating[hash] = local", "p.checkUntilSettled(", "addReveal in-flight before verify")
	assertOrder(addRevealBody, "p.checkUntilSettled(", "p.markers[key] = hash", "addReveal marker reserved after verify")
	assertOrder(addRevealBody, "if err != nil { err = p.refuse(hash, peer, err) p.mu.Unlock() return err }", "p.markers[key] = hash", "addReveal no marker on error")

	addActionBody := text(findFunc(fGhostPool, "*Pool", "addAction").Body)
	assertOrder(addActionBody, "p.actionChecks[hash] = local", "p.checkUntilSettled(", "addAction in-flight before verify")
	assertOrder(addActionBody, "if err != nil { err = p.refuse(hash, peer, err) p.mu.Unlock() return err }", "p.actions[key] = hash", "addAction key reserved after verify")

	failedProofBody := text(findFunc(fGhostPool, "", "failedProof").Body)
	assertContains(failedProofBody, "if err == nil || errors.Is(err, ghostpriv.ErrNoVerifier) { return false }", "failedProof excludes ErrNoVerifier")
	permRefusalBody := text(findFunc(fGhostPool, "", "permanentRefusal").Body)
	assertContains(permRefusalBody, "if err == nil || errors.Is(err, ghostpriv.ErrNoVerifier) { return false }", "permanentRefusal excludes ErrNoVerifier")

	// Verify AST verifier panic and ProofGate isolation invariants.
	verifyPreimageBody := text(findFunc(fPreimage, "", "VerifyPreimage").Body)
	assertContains(verifyPreimageBody, `if errors.Is(err, ErrVerifierPanic) || strings.Contains(err.Error(), "verifier panicked")`, "VerifyPreimage catches panic")

	proofChargedBody := text(findFunc(fProofCheck, "", "ProofCharged").Body)
	assertContains(proofChargedBody, "return errors.Is(err, ErrProofFailed) || errors.Is(err, ErrProofTxOversized)", "ProofCharged exact predicate")

	proofGateCheckBody := text(findFunc(fProofCheck, "*ProofGate", "Check").Body)
	assertContains(proofGateCheckBody, "case errors.Is(err, ghostpriv.ErrNoVerifier), errors.Is(err, ghostpriv.ErrStatementUnsupported), errors.Is(err, ghostpriv.ErrPreimageDomain), errors.Is(err, ghostpriv.ErrVerifierPanic): return fmt.Errorf(\"%w: %w\", ErrProofUnsupported, err)", "ProofGate panic to ErrProofUnsupported")

	// Verify AST LegacyPool price-bump formula and SigVerifier queue shares.
	listAddBody := text(findFunc(fLegacyList, "*list", "Add").Body)
	assertContains(listAddBody, "if old.GasFeeCapCmp(tx) >= 0 || old.GasTipCapCmp(tx) >= 0 { return false, nil }", "list.Add strict fee/tip increase")
	assertContains(listAddBody, "a := big.NewInt(100 + int64(priceBump))", "list.Add priceBump numerator")
	assertContains(listAddBody, "b := big.NewInt(100)", "list.Add priceBump denominator")

	sigNewBody := text(findFunc(fSigCheck, "", "NewSigVerifier").Body)
	assertContains(sigNewBody, "peers := queue * 3 / 4", "NewSigVerifier peer share")
	assertContains(sigNewBody, "rpc := queue - peers", "NewSigVerifier rpc share")

	// Compute binding gas values directly from the extracted constants.
	txGas := mustConst(env, "TxGas")
	sigByteGas := mustConst(env, "AccountTxSigByteGas")
	mldsaPub := mustConst(env, "GhostMLDSA44PublicKeySize")
	slhPub := mustConst(env, "GhostSLHDSAPublicKeySize")
	rescuePub := mustConst(env, "GhostRescuePublicKeySize")
	mldsaBindingGas := txGas + sigByteGas*(2+mldsaPub)
	rescueBindingGas := txGas + sigByteGas*(2+rescuePub)
	slhBindingGas := txGas + sigByteGas*(2+slhPub)
	minBindGas := mldsaBindingGas
	if rescueBindingGas < minBindGas {
		minBindGas = rescueBindingGas
	}

	fmt.Println("-- Generated from pinned node sources by project.go.")
	fmt.Println("-- Do not edit by hand; regenerate via project.py.")
	fmt.Println("")
	fmt.Println("namespace Ghost.TxPool")
	fmt.Println("")
	fmt.Println("-- Transaction type bytes.")
	for _, kv := range []struct {
		lean, goName string
	}{
		{"legacyTxType", "LegacyTxType"},
		{"accessListTxType", "AccessListTxType"},
		{"dynamicFeeTxType", "DynamicFeeTxType"},
		{"blobTxType", "BlobTxType"},
		{"setCodeTxType", "setCodeTxType"},
		{"ghostRevealTxType", "GhostRevealTxType"},
		{"ghostDataRevealTxType", "GhostDataRevealTxType"},
		{"ghostAccountTxType", "GhostAccountTxType"},
		{"ghostPolicyRevealTxType", "GhostPolicyRevealTxType"},
		{"ghostPolicyActionTxType", "GhostPolicyActionTxType"},
		{"ghostBundleTxType", "GhostBundleTxType"},
		{"ghostPublicRootTxType", "GhostPublicRootTxType"},
		{"ghostBindingTxType", "GhostBindingTxType"},
		{"ghostDirectRevealTxType", "GhostDirectRevealTxType"},
	} {
		fmt.Printf("def %s : Nat := %d\n", kv.lean, mustConst(env, kv.goName))
	}

	fmt.Println("")
	fmt.Println("-- Envelope sizes and gas constants.")
	for _, kv := range []struct {
		lean, goName string
	}{
		{"ghostRevealEnvelopeSize", "GhostRevealEnvelopeSize"},
		{"ghostRevealV1EnvelopeSize", "GhostRevealV1EnvelopeSize"},
		{"ghostDataRevealEnvelopeSize", "GhostDataRevealEnvelopeSize"},
		{"ghostPolicyRevealEnvelopeSize", "GhostPolicyRevealEnvelopeSize"},
		{"ghostPolicyActionEnvelopeSize", "GhostPolicyActionEnvelopeSize"},
		{"ghostRevealGas", "GhostRevealGas"},
		{"ghostRevealV1Gas", "GhostRevealV1Gas"},
		{"ghostDataRevealGas", "GhostDataRevealGas"},
		{"ghostPolicyRevealGas", "GhostPolicyRevealGas"},
		{"ghostPolicyActionGas", "GhostPolicyActionGas"},
		{"ghostBundleHeaderSize", "GhostBundleHeaderSize"},
		{"ghostBundleProofSize", "GhostBundleProofSize"},
		{"ghostBundleBodySize", "GhostBundleBodySize"},
		{"ghostBundleMaxReveals", "GhostBundleMaxReveals"},
		{"ghostBundleFixedSize", "GhostBundleFixedSize"},
		{"ghostBundlePerRevealGas", "GhostBundlePerRevealGas"},
		{"ghostBindingSize", "GhostBindingSize"},
		{"ghostPublicRootHeaderSize", "GhostPublicRootHeaderSize"},
		{"ghostPublicRootProofSize", "GhostPublicRootProofSize"},
		{"ghostPublicRootFixedSize", "GhostPublicRootFixedSize"},
		{"minBlockGasLimit", "MinBlockGasLimit"},
		{"maxBlockGasLimit", "MaxBlockGasLimit"},
		{"txGas", "TxGas"},
		{"accountTxSigByteGas", "AccountTxSigByteGas"},
		{"ghostMLDSA44PublicKeySize", "GhostMLDSA44PublicKeySize"},
		{"ghostSLHDSAPublicKeySize", "GhostSLHDSAPublicKeySize"},
		{"ghostRescuePublicKeySize", "GhostRescuePublicKeySize"},
	} {
		fmt.Printf("def %s : Nat := %d\n", kv.lean, mustConst(env, kv.goName))
	}
	fmt.Printf("def mldsaBindingTxGas : Nat := %d\n", mldsaBindingGas)
	fmt.Printf("def rescueBindingTxGas : Nat := %d\n", rescueBindingGas)
	fmt.Printf("def slhBindingTxGas : Nat := %d\n", slhBindingGas)
	fmt.Printf("def minBindingTxGas : Nat := %d\n", minBindGas)

	fmt.Println("")
	fmt.Println("-- GhostPool capacity and peer bounds.")
	for _, kv := range []struct {
		lean, goName string
	}{
		{"maxReveals", "MaxReveals"},
		{"maxBytes", "MaxBytes"},
		{"maxActions", "MaxActions"},
		{"maxActionBytes", "MaxActionBytes"},
		{"maxBundles", "MaxBundles"},
		{"peerRevealsPerBlock", "PeerRevealsPerBlock"},
		{"peerMaxInFlight", "PeerMaxInFlight"},
		{"peerMaxHeld", "PeerMaxHeld"},
		{"peerMaxHeldBytes", "PeerMaxHeldBytes"},
		{"peerMaxFailedProofs", "PeerMaxFailedProofs"},
		{"maxValidations", "maxValidations"},
		{"maxRevalidations", "maxRevalidations"},
		{"maxRejected", "maxRejected"},
		{"maxVerifiedProofs", "maxVerifiedProofs"},
		{"maxRPCPeers", "maxRPCPeers"},
		{"maxPeerPenalties", "maxPeerPenalties"},
	} {
		fmt.Printf("def %s : Nat := %d\n", kv.lean, mustConst(env, kv.goName))
	}

	fmt.Println("")
	fmt.Println("-- LegacyPool default caps and replacement parameters.")
	fmt.Printf("def txSlotSize : Nat := %d\n", mustConst(env, "txSlotSize"))
	fmt.Printf("def txMaxSize : Nat := %d\n", mustConst(env, "txMaxSize"))
	for _, kv := range []struct {
		lean, field string
	}{
		{"defaultPriceLimit", "PriceLimit"},
		{"defaultPriceBump", "PriceBump"},
		{"defaultAccountSlots", "AccountSlots"},
		{"defaultGlobalSlots", "GlobalSlots"},
		{"defaultAccountQueue", "AccountQueue"},
		{"defaultGlobalQueue", "GlobalQueue"},
	} {
		v, ok := legacyCfg[kv.field]
		if !ok {
			panic("missing DefaultConfig." + kv.field)
		}
		fmt.Printf("def %s : Nat := %d\n", kv.lean, v)
	}

	fmt.Println("")
	fmt.Println("-- Proof-carrying 0x52 and statement-checker admission bounds.")
	for _, kv := range []struct {
		lean, goName string
	}{
		{"accountTxMaxBytes", "AccountTxMaxBytes"},
		{"proofTxMaxBytes", "ProofTxMaxBytes"},
		{"proofTxMaxHeld", "ProofTxMaxHeld"},
		{"proofPeerBudget", "ProofPeerBudget"},
		{"proofFailLimit", "ProofFailLimit"},
		{"proofCheckSlots", "ProofCheckSlots"},
		{"proofChecksPerHead", "ProofChecksPerHead"},
		{"proofRPCChecksPerHead", "ProofRPCChecksPerHead"},
		{"proofSenderChecksPerHead", "ProofSenderChecksPerHead"},
		{"proofSenderBarBlocks", "ProofSenderBarBlocks"},
		{"proofRejectedMemory", "ProofRejectedMemory"},
		{"preimageVerifyGas", "PreimageVerifyGas"},
		{"statementCheckerWordGas", "StatementCheckerWordGas"},
		{"statementPreimageCode", "StatementPreimage"},
		{"preimageContextSize", "PreimageContextSize"},
		{"actionProofSize", "ActionProofSize"},
		{"preimageInputSize", "PreimageInputSize"},
		{"sigVerifyWorkers", "SigVerifyWorkers"},
		{"sigVerifyQueue", "SigVerifyQueue"},
		{"sigFailureCacheSize", "SigFailureCacheSize"},
		{"sigPeerBudget", "SigPeerBudget"},
		{"sigRPCConnBudget", "SigRPCConnBudget"},
		{"sigRPCBudget", "SigRPCBudget"},
	} {
		fmt.Printf("def %s : Nat := %d\n", kv.lean, mustConst(env, kv.goName))
	}

	fmt.Println("")
	fmt.Println("end Ghost.TxPool")
}
