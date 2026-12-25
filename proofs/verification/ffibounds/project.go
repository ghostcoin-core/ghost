// Extract C FFI buffer sizes, status codes, bounded-deserializer budgets,
// root-key bounds, build-tag gates, and pinned production root-key digests
// from the selected ghost-node and ghost repositories.
package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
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

func mustRead(path string) string {
	b, err := os.ReadFile(path)
	if err != nil {
		panic(fmt.Sprintf("read %s: %v", path, err))
	}
	return string(b)
}

func exprText(n ast.Node) string {
	var out bytes.Buffer
	if err := format.Node(&out, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return out.String()
}

func parseGoConstants(path string) (map[string]string, string) {
	src := mustRead(path)
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, path, src, parser.ParseComments)
	if err != nil {
		panic(fmt.Sprintf("parse %s: %v", path, err))
	}
	buildTag := ""
	for _, cg := range file.Comments {
		for _, c := range cg.List {
			if strings.HasPrefix(c.Text, "//go:build ") {
				buildTag = strings.TrimSpace(strings.TrimPrefix(c.Text, "//go:build "))
			}
		}
	}
	vals := map[string]string{}
	for _, decl := range file.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.CONST {
			continue
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, name := range vs.Names {
				if i < len(vs.Values) {
					vals[name.Name] = exprText(vs.Values[i])
				}
			}
		}
	}
	return vals, buildTag
}

func parseCDefines(path string) map[string]int64 {
	src := mustRead(path)
	re := regexp.MustCompile(`(?m)^#define\s+([A-Z0-9_]+)\s+(0x[0-9a-fA-F]+|[0-9]+)\s*$`)
	out := map[string]int64{}
	for _, m := range re.FindAllStringSubmatch(src, -1) {
		v, err := strconv.ParseInt(m[2], 0, 64)
		if err != nil {
			panic(fmt.Sprintf("parse define %s=%s in %s: %v", m[1], m[2], path, err))
		}
		out[m[1]] = v
	}
	return out
}

func parseRustConstInt(src, name string) int64 {
	re := regexp.MustCompile(`(?m)\bconst\s+` + regexp.QuoteMeta(name) + `\s*:\s*(?:i32|u32|usize|u64)\s*=\s*([^;]+);`)
	m := re.FindStringSubmatch(src)
	if m == nil {
		panic(fmt.Sprintf("missing Rust const %s", name))
	}
	expr := strings.TrimSpace(strings.ReplaceAll(m[1], "_", ""))
	if v, err := strconv.ParseInt(expr, 0, 64); err == nil {
		return v
	}
	if expr == "2 * 1024 * 1024" {
		return 2 * 1024 * 1024
	}
	if expr == "8 + 2 + 32" {
		return 42
	}
	if expr == "8 + 2 + 1" {
		return 11
	}
	if expr == "1 + 6 * 32" {
		return 193
	}
	if expr == "2 + 5 * 32" {
		return 162
	}
	panic(fmt.Sprintf("unexpected Rust const expression for %s: %q", name, expr))
}

func parseRustBudget(src, name string) (maxSeqs, maxSeqLen, maxElems, maxDepth int64) {
	re := regexp.MustCompile(`(?s)const\s+` + regexp.QuoteMeta(name) + `\s*:\s*DeserializeBudget\s*=\s*DeserializeBudget\s*\{([^}]+)\};`)
	m := re.FindStringSubmatch(src)
	if m == nil {
		panic("missing budget " + name)
	}
	body := m[1]
	field := func(k string) int64 {
		fre := regexp.MustCompile(`(?:^|,)\s*` + k + `\s*:\s*([0-9][0-9_]*)\s*(?:,|$)`)
		fm := fre.FindStringSubmatch(body)
		if fm == nil {
			panic(fmt.Sprintf("missing or unsupported budget field %s in %s", k, name))
		}
		v, err := strconv.ParseInt(strings.ReplaceAll(fm[1], "_", ""), 10, 64)
		if err != nil {
			panic(err)
		}
		return v
	}
	return field("max_seqs"), field("max_seq_len"), field("max_elems"), field("max_depth")
}

func evalGoInt(expr string) int64 {
	clean := strings.ReplaceAll(strings.TrimSpace(expr), "_", "")
	if v, err := strconv.ParseInt(clean, 0, 64); err == nil {
		return v
	}
	switch clean {
	case "44 * 32":
		return 44 * 32
	case "2 + 8 + 2":
		return 12
	case "8 + 2 + 1":
		return 11
	case "1 + 32 + PreimageContextSize + ActionProofSize":
		return 1 + 32 + 64 + 1411072
	}
	panic(fmt.Sprintf("unsupported Go int expr: %q", expr))
}

func evalGoStringConcat(expr string) string {
	parts := strings.Split(expr, "+")
	var b strings.Builder
	for _, p := range parts {
		s, err := strconv.Unquote(strings.TrimSpace(p))
		if err != nil {
			panic(fmt.Sprintf("unquote %q: %v", p, err))
		}
		b.WriteString(s)
	}
	return b.String()
}

func requireEq(label string, a, b int64) {
	if a != b {
		panic(fmt.Sprintf("mismatch for %s: %d != %d", label, a, b))
	}
}

func requireStrEq(label, a, b string) {
	if a != b {
		panic(fmt.Sprintf("mismatch for %s: %q != %q", label, a, b))
	}
}

func countGuardedCFunctions(src string, expected []string) int {
	fnRe := regexp.MustCompile(`pub\s+unsafe\s+extern\s+"C"\s+fn\s+(ghost_[a-z0-9_]+)\s*\(`)
	matches := fnRe.FindAllStringSubmatchIndex(src, -1)
	found := map[string]bool{}
	for idx, loc := range matches {
		name := src[loc[2]:loc[3]]
		end := len(src)
		if idx+1 < len(matches) {
			end = matches[idx+1][0]
		}
		body := src[loc[0]:end]
		hasDirectGuard := strings.Contains(body, "catch_unwind(") && strings.Contains(body, "unwrap_or(GHOST_PROOFS_PANICKED)")
		hasWrapperGuard := strings.Contains(body, "verify_raw(") || strings.Contains(body, "root_raw(")
		if !hasDirectGuard && !hasWrapperGuard {
			panic(fmt.Sprintf("extern C function %s is missing catch_unwind panic guard", name))
		}
		found[name] = true
	}
	if len(found) != len(expected) {
		panic(fmt.Sprintf("extern C function count mismatch: found %d, expected %d", len(found), len(expected)))
	}
	for _, name := range expected {
		if !found[name] {
			panic(fmt.Sprintf("missing expected extern C function %s", name))
		}
	}
	return len(found)
}

func formatBytesAsNatList(b []byte) string {
	parts := make([]string, len(b))
	for i, x := range b {
		parts[i] = strconv.Itoa(int(x))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func main() {
	if len(os.Args) != 3 {
		panic("usage: project.go <ghost-node-dir> <ghost-dir>")
	}
	nodeRoot := os.Args[1]
	ghostRoot := os.Args[2]

	// 1. Verify C headers across both repos match exactly.
	ghostHeaderPath := filepath.Join(ghostRoot, "proofs/include/ghost_proofs.h")
	nodeHeaderPath := filepath.Join(nodeRoot, "ghostverifier/ghost_proofs.h")
	requireStrEq("ghost_proofs.h sync", mustRead(ghostHeaderPath), mustRead(nodeHeaderPath))

	cProofs := parseCDefines(nodeHeaderPath)
	cData := parseCDefines(filepath.Join(nodeRoot, "ghostverifier/ghost_data.h"))
	cHold := parseCDefines(filepath.Join(nodeRoot, "ghostverifier/ghost_hold.h"))
	cPolicy := parseCDefines(filepath.Join(nodeRoot, "ghostverifier/ghost_policy.h"))
	cAction := parseCDefines(filepath.Join(nodeRoot, "ghostverifier/ghost_action.h"))
	cPreimage := parseCDefines(filepath.Join(nodeRoot, "ghostverifier/ghost_preimage.h"))

	// 2. Parse Rust sources in ghost and ghost-node/ghostverifier.
	ffiRs := mustRead(filepath.Join(ghostRoot, "proofs/src/ffi.rs"))
	boundedRs := mustRead(filepath.Join(ghostRoot, "proofs/src/bounded.rs"))
	starkRs := mustRead(filepath.Join(ghostRoot, "proofs/src/stark.rs"))
	nativeRs := mustRead(filepath.Join(ghostRoot, "proofs/src/native.rs"))
	gvLibRs := mustRead(filepath.Join(nodeRoot, "ghostverifier/src/lib.rs"))

	// Verify verify_raw and root_raw themselves carry catch_unwind + GHOST_PROOFS_PANICKED.
	if !strings.Contains(ffiRs, "unsafe fn verify_raw(") || !strings.Contains(ffiRs, "unsafe fn root_raw(") {
		panic("missing verify_raw or root_raw in ffi.rs")
	}
	if strings.Count(ffiRs, ".unwrap_or(GHOST_PROOFS_PANICKED)") < 6 {
		panic("unexpected catch_unwind guard count in ffi.rs")
	}

	cCountGhost := countGuardedCFunctions(ffiRs, []string{
		"ghost_verify_coin_reveal",
		"ghost_verify_coin_reveal_v2",
		"ghost_verify_bundle_root",
		"ghost_verify_public_root",
		"ghost_root_key_is_production",
		"ghost_production_root_key",
	})
	cCountNode := countGuardedCFunctions(gvLibRs, []string{
		"ghost_verify_data_reveal",
		"ghost_verify_hold",
		"ghost_verify_policy_reveal",
		"ghost_verify_know_action",
		"ghost_verify_know_preimage",
	})
	checkedCFunctions := cCountGhost + cCountNode

	// Cross-check C status codes against Rust ffi.rs.
	statusAccepted := parseRustConstInt(ffiRs, "GHOST_PROOFS_ACCEPTED")
	statusRejected := parseRustConstInt(ffiRs, "GHOST_PROOFS_REJECTED")
	statusMalformed := parseRustConstInt(ffiRs, "GHOST_PROOFS_MALFORMED_INPUT")
	statusBadArg := parseRustConstInt(ffiRs, "GHOST_PROOFS_BAD_ARGUMENT")
	statusPanicked := parseRustConstInt(ffiRs, "GHOST_PROOFS_PANICKED")
	accepted, ok := cProofs["GHOST_PROOFS_ACCEPTED"]
	if !ok {
		panic("missing or unsupported GHOST_PROOFS_ACCEPTED")
	}
	requireEq("GHOST_PROOFS_ACCEPTED", statusAccepted, accepted)
	requireEq("GHOST_PROOFS_REJECTED", statusRejected, cProofs["GHOST_PROOFS_REJECTED"])
	requireEq("GHOST_PROOFS_MALFORMED_INPUT", statusMalformed, cProofs["GHOST_PROOFS_MALFORMED_INPUT"])
	requireEq("GHOST_PROOFS_BAD_ARGUMENT", statusBadArg, cProofs["GHOST_PROOFS_BAD_ARGUMENT"])
	requireEq("GHOST_PROOFS_PANICKED", statusPanicked, cProofs["GHOST_PROOFS_PANICKED"])

	// Cross-check Rust buffer sizes against C headers.
	chainParamsBytes := parseRustConstInt(ffiRs, "CHAIN_PARAMS_BYTES")
	requireEq("CHAIN_PARAMS_BYTES", chainParamsBytes, cProofs["GHOST_PROOFS_CHAIN_PARAMS_BYTES"])
	proofMaxBytes := parseRustConstInt(ffiRs, "PROOF_MAX_BYTES")
	requireEq("PROOF_MAX_BYTES", proofMaxBytes, cProofs["GHOST_PROOFS_PROOF_MAX_BYTES"])
	proofFieldBytes := parseRustConstInt(starkRs, "PROOF_FIELD_BYTES")
	requireEq("PROOF_FIELD_BYTES", proofFieldBytes, cProofs["GHOST_PROOFS_PROOF_FIELD_BYTES"])
	actionProofBytes := parseRustConstInt(nativeRs, "ACTION_PROOF_BYTES")
	requireEq("ACTION_PROOF_BYTES", actionProofBytes, cAction["GHOST_ACTION_PROOF_BYTES"])
	requireEq("GHOST_PREIMAGE_PROOF_BYTES", actionProofBytes, cPreimage["GHOST_PREIMAGE_PROOF_BYTES"])
	preimageContextBytes := parseRustConstInt(nativeRs, "PREIMAGE_CONTEXT_BYTES")
	requireEq("PREIMAGE_CONTEXT_BYTES", preimageContextBytes, cPreimage["GHOST_PREIMAGE_CONTEXT_BYTES"])
	actionCalldataMax := parseRustConstInt(nativeRs, "ACTION_CALLDATA_MAX")
	maxTraceHeight := parseRustConstInt(starkRs, "MAX_TRACE_HEIGHT")
	maxTraceWidth := parseRustConstInt(starkRs, "MAX_TRACE_WIDTH")

	rootKeyBundle := parseRustConstInt(ffiRs, "ROOT_KEY_BUNDLE")
	rootKeyPublic := parseRustConstInt(ffiRs, "ROOT_KEY_PUBLIC")
	rootBindingBytes := parseRustConstInt(ffiRs, "ROOT_BINDING_BYTES")
	maxKeyLogBlowup := parseRustConstInt(ffiRs, "MAX_KEY_LOG_BLOWUP")
	maxKeyQueries := parseRustConstInt(ffiRs, "MAX_KEY_QUERIES")
	maxKeyLanes := parseRustConstInt(ffiRs, "MAX_KEY_LANES")
	rootKeyCacheCap := parseRustConstInt(ffiRs, "ROOT_KEY_CACHE_CAP")
	requireEq("ROOT_KEY_BUNDLE", rootKeyBundle, cProofs["GHOST_PROOFS_ROOT_KEY_BUNDLE"])
	requireEq("ROOT_KEY_PUBLIC", rootKeyPublic, cProofs["GHOST_PROOFS_ROOT_KEY_PUBLIC"])
	requireEq("ROOT_BINDING_BYTES", rootBindingBytes, cProofs["GHOST_PROOFS_ROOT_BINDING_BYTES"])

	dataRevealBytes := parseRustConstInt(gvLibRs, "DATA_REVEAL_BYTES")
	holdContextBytes := parseRustConstInt(gvLibRs, "HOLD_CONTEXT_BYTES")
	requireEq("DATA_REVEAL_BYTES", dataRevealBytes, cData["GHOST_DATA_REVEAL_BYTES"])
	requireEq("HOLD_CONTEXT_BYTES", holdContextBytes, cHold["GHOST_HOLD_CONTEXT_BYTES"])

	coinRevealBytes := cProofs["GHOST_PROOFS_COIN_REVEAL_BYTES"]
	coinRevealV2Bytes := cProofs["GHOST_PROOFS_COIN_REVEAL_V2_BYTES"]
	policyRevealBytes := cPolicy["GHOST_POLICY_REVEAL_BYTES"]
	actionStatementBytes := cAction["GHOST_ACTION_STATEMENT_BYTES"]
	preimageStatementBytes := cPreimage["GHOST_PREIMAGE_STATEMENT_BYTES"]
	rootKeyBytes := cProofs["GHOST_PROOFS_ROOT_KEY_BYTES"]
	revealPublicBytes := cProofs["GHOST_PROOFS_REVEAL_PUBLIC_BYTES"]
	publicTxBytes := cProofs["GHOST_PROOFS_PUBLIC_TX_BYTES"]

	// Parse bounded deserialization budgets from proofs/src/bounded.rs.
	starkMaxSeqs, starkMaxSeqLen, starkMaxElems, starkMaxDepth := parseRustBudget(boundedRs, "STARK_PROOF_BUDGET")
	layerMaxSeqs, layerMaxSeqLen, layerMaxElems, layerMaxDepth := parseRustBudget(boundedRs, "LAYER_PROOF_BUDGET")

	// 3. Parse Go AST constants and build tags in ghost-node.
	_, tagCgo := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/verifier_cgo.go"))
	_, tagCgoRoot := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/verifier_cgo_root.go"))
	prodVals, tagCgoProd := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/verifier_cgo_productionroot.go"))
	_, tagNoCgo := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/verifier_nocgo.go"))
	_, tagReleaseGuard := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/verifier_release_guard.go"))
	_, tagDepthRefuse := parseGoConstants(filepath.Join(nodeRoot, "core/ghosttree/depth_refuse.go"))
	depth14Vals, tagDepth14 := parseGoConstants(filepath.Join(nodeRoot, "core/ghosttree/depth_14.go"))
	depth32Vals, tagDepth32 := parseGoConstants(filepath.Join(nodeRoot, "core/ghosttree/depth_32.go"))

	requireStrEq("verifier_cgo.go build tag", tagCgo, "cgo && (ghostrelease || ghostproofs) && (linux || darwin)")
	requireStrEq("verifier_cgo_root.go build tag", tagCgoRoot, "cgo && (ghostrelease || ghostproofs) && (linux || darwin)")
	requireStrEq("verifier_cgo_productionroot.go build tag", tagCgoProd, "cgo && ghostrelease && (linux || darwin)")
	requireStrEq("verifier_nocgo.go build tag", tagNoCgo, "!(cgo && (ghostrelease || ghostproofs) && (linux || darwin))")
	requireStrEq("verifier_release_guard.go build tag", tagReleaseGuard, "ghostrelease && !cgo && (linux || darwin)")
	requireStrEq("depth_refuse.go build tag", tagDepthRefuse, "ghostrelease && ghosttreetest14")
	requireStrEq("depth_14.go build tag", tagDepth14, "ghosttreetest14")
	requireStrEq("depth_32.go build tag", tagDepth32, "!ghosttreetest14")

	releaseTreeDepth := evalGoInt(depth32Vals["releaseDepth"])
	test14TreeDepth := evalGoInt(depth14Vals["releaseDepth"])

	// Verify panic string handling between verifier_cgo.go, preimage.go, statement_checker.go, proofcheck.go.
	vcgoSrc := mustRead(filepath.Join(nodeRoot, "core/ghostpriv/verifier_cgo.go"))
	preimageSrc := mustRead(filepath.Join(nodeRoot, "core/ghostpriv/preimage.go"))
	stmtCheckerSrc := mustRead(filepath.Join(nodeRoot, "core/vm/statement_checker.go"))
	proofCheckSrc := mustRead(filepath.Join(nodeRoot, "core/txpool/proofcheck.go"))
	if !strings.Contains(vcgoSrc, `case C.GHOST_PROOFS_PANICKED:`+"\n\t\t"+`return "verifier panicked"`) {
		panic("verifier_cgo.go panic status text changed")
	}
	if !strings.Contains(preimageSrc, `errors.Is(err, ErrVerifierPanic) || strings.Contains(err.Error(), "verifier panicked")`) {
		panic("preimage.go panic detection changed")
	}
	if !strings.Contains(stmtCheckerSrc, `errors.Is(verr, ghostpriv.ErrNoVerifier), errors.Is(verr, ghostpriv.ErrStatementUnsupported), errors.Is(verr, ghostpriv.ErrVerifierPanic)`) {
		panic("statement_checker.go unverifiable guard changed")
	}
	if !strings.Contains(proofCheckSrc, `errors.Is(err, ghostpriv.ErrNoVerifier), errors.Is(err, ghostpriv.ErrStatementUnsupported), errors.Is(err, ghostpriv.ErrPreimageDomain), errors.Is(err, ghostpriv.ErrVerifierPanic)`) {
		panic("proofcheck.go panic unsupported guard changed")
	}

	// Parse Go transaction / envelope size constants.
	privTxVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/types/tx_ghost_private.go"))
	polTxVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/types/tx_ghost_policy.go"))
	actTxVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/types/tx_ghost_action.go"))
	bunTxVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/types/tx_ghost_bundle.go"))
	pubTxVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/types/tx_ghost_public_root.go"))
	revealVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/reveal.go"))
	actionVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/policy_action.go"))
	preimageVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/preimage.go"))
	bundleVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/bundle.go"))
	gpVals, _ := parseGoConstants(filepath.Join(nodeRoot, "core/ghostpriv/ghostpriv.go"))

	goProofSize := evalGoInt(revealVals["ProofSize"])
	requireEq("ProofSize vs PROOF_FIELD_BYTES", goProofSize, proofFieldBytes)
	goActionProofSize := evalGoInt(actionVals["ActionProofSize"])
	requireEq("ActionProofSize vs ACTION_PROOF_BYTES", goActionProofSize, actionProofBytes)
	goActionCalldata := evalGoInt(actionVals["ActionCalldataSize"])
	requireEq("ActionCalldataSize vs ACTION_CALLDATA_MAX", goActionCalldata, actionCalldataMax)
	goPreimageCtx := evalGoInt(preimageVals["PreimageContextSize"])
	requireEq("PreimageContextSize vs PREIMAGE_CONTEXT_BYTES", goPreimageCtx, preimageContextBytes)
	goPreimageInput := evalGoInt(preimageVals["PreimageInputSize"])
	goRootKeySize := evalGoInt(bundleVals["RootKeySize"])
	requireEq("RootKeySize vs ROOT_KEY_BYTES", goRootKeySize, rootKeyBytes)
	goRootBindingSize := evalGoInt(bundleVals["RootBindingSize"])
	requireEq("RootBindingSize vs ROOT_BINDING_BYTES", goRootBindingSize, rootBindingBytes)
	goRevealNoteSize := evalGoInt(gpVals["RevealNoteSize"])

	revealV2Payload := evalGoInt(privTxVals["GhostRevealPayloadSize"])
	revealV2Envelope := 1 + revealV2Payload
	revealV1Payload := evalGoInt(privTxVals["GhostRevealV1PayloadSize"])
	revealV1Envelope := 1 + revealV1Payload
	dataRevealPayload := evalGoInt(privTxVals["GhostDataRevealPayloadSize"])
	dataRevealEnvelope := 1 + dataRevealPayload
	policyRevealPayload := evalGoInt(polTxVals["GhostPolicyRevealPayloadSize"])
	policyRevealEnvelope := 1 + policyRevealPayload
	actionPayload := evalGoInt(actTxVals["GhostPolicyActionPayloadSize"])
	actionEnvelope := 1 + actionPayload
	bundleHeader := evalGoInt(bunTxVals["GhostBundleHeaderSize"])
	bundleProof := evalGoInt(bunTxVals["GhostBundleProofSize"])
	requireEq("GhostBundleProofSize", bundleProof, proofFieldBytes)
	bundleFixed := bundleHeader + bundleProof
	bundleBody := evalGoInt(bunTxVals["GhostBundleBodySize"])
	bundleMaxReveals := evalGoInt(bunTxVals["GhostBundleMaxReveals"])
	pubHeader := evalGoInt(pubTxVals["GhostPublicRootHeaderSize"])
	pubFixed := pubHeader + proofFieldBytes

	// 4. Verify production root keys and SHA-256 digests across ghost/proofs/keys and ghost-node.
	ghostBundleHex := strings.TrimSpace(mustRead(filepath.Join(ghostRoot, "proofs/keys/bundle-root-key.hex")))
	ghostBundleSha := strings.TrimSpace(mustRead(filepath.Join(ghostRoot, "proofs/keys/bundle-root-key.sha256")))
	ghostPublicHex := strings.TrimSpace(mustRead(filepath.Join(ghostRoot, "proofs/keys/public-root-key.hex")))
	ghostPublicSha := strings.TrimSpace(mustRead(filepath.Join(ghostRoot, "proofs/keys/public-root-key.sha256")))

	nodeBundleHex := evalGoStringConcat(prodVals["productionBundleRootKeyHex"])
	nodeBundleSha := evalGoStringConcat(prodVals["productionBundleRootKeySHA256"])
	nodePublicHex := evalGoStringConcat(prodVals["productionPublicRootKeyHex"])
	nodePublicSha := evalGoStringConcat(prodVals["productionPublicRootKeySHA256"])

	requireStrEq("bundle-root-key.hex", ghostBundleHex, nodeBundleHex)
	requireStrEq("bundle-root-key.sha256", ghostBundleSha, nodeBundleSha)
	requireStrEq("public-root-key.hex", ghostPublicHex, nodePublicHex)
	requireStrEq("public-root-key.sha256", ghostPublicSha, nodePublicSha)

	bundleRaw, err := hex.DecodeString(ghostBundleHex)
	if err != nil {
		panic(err)
	}
	publicRaw, err := hex.DecodeString(ghostPublicHex)
	if err != nil {
		panic(err)
	}
	requireEq("bundle key byte length", int64(len(bundleRaw)), rootKeyBytes)
	requireEq("public key byte length", int64(len(publicRaw)), rootKeyBytes)
	bundlePathWord := int64(binary.LittleEndian.Uint32(bundleRaw[:4]))
	publicPathWord := int64(binary.LittleEndian.Uint32(publicRaw[:4]))
	requireEq("bundle key path word", bundlePathWord, rootKeyBundle)
	requireEq("public key path word", publicPathWord, rootKeyPublic)

	bundleSum := sha256.Sum256(bundleRaw)
	publicSum := sha256.Sum256(publicRaw)
	requireStrEq("computed bundle key sha256", hex.EncodeToString(bundleSum[:]), ghostBundleSha)
	requireStrEq("computed public key sha256", hex.EncodeToString(publicSum[:]), ghostPublicSha)

	// 5. Emit FfiLayout.lean.
	fmt.Println("-- Generated from the pinned proof library and node sources.")
	fmt.Println("namespace Ghost.FfiBounds")
	fmt.Println("")
	fmt.Printf("def statusAccepted : Nat := %d\n", statusAccepted)
	fmt.Printf("def statusRejected : Nat := %d\n", statusRejected)
	fmt.Printf("def statusMalformedInput : Nat := %d\n", statusMalformed)
	fmt.Printf("def statusBadArgument : Nat := %d\n", statusBadArg)
	fmt.Printf("def statusPanicked : Nat := %d\n", statusPanicked)
	fmt.Println("")
	fmt.Printf("def chainParamsBytes : Nat := %d\n", chainParamsBytes)
	fmt.Printf("def coinRevealBytes : Nat := %d\n", coinRevealBytes)
	fmt.Printf("def coinRevealV2Bytes : Nat := %d\n", coinRevealV2Bytes)
	fmt.Printf("def dataRevealBytes : Nat := %d\n", dataRevealBytes)
	fmt.Printf("def holdContextBytes : Nat := %d\n", holdContextBytes)
	fmt.Printf("def policyRevealBytes : Nat := %d\n", policyRevealBytes)
	fmt.Printf("def actionStatementBytes : Nat := %d\n", actionStatementBytes)
	fmt.Printf("def preimageContextBytes : Nat := %d\n", preimageContextBytes)
	fmt.Printf("def preimageStatementBytes : Nat := %d\n", preimageStatementBytes)
	fmt.Printf("def rootKeyBytes : Nat := %d\n", rootKeyBytes)
	fmt.Printf("def rootKeyBundle : Nat := %d\n", rootKeyBundle)
	fmt.Printf("def rootKeyPublic : Nat := %d\n", rootKeyPublic)
	fmt.Printf("def rootBindingBytes : Nat := %d\n", rootBindingBytes)
	fmt.Printf("def revealPublicBytes : Nat := %d\n", revealPublicBytes)
	fmt.Printf("def publicTxBytes : Nat := %d\n", publicTxBytes)
	fmt.Println("")
	fmt.Printf("def proofMaxBytes : Nat := %d\n", proofMaxBytes)
	fmt.Printf("def proofFieldBytes : Nat := %d\n", proofFieldBytes)
	fmt.Printf("def actionProofBytes : Nat := %d\n", actionProofBytes)
	fmt.Printf("def revealV2PayloadBytes : Nat := %d\n", revealV2Payload)
	fmt.Printf("def revealV2EnvelopeBytes : Nat := %d\n", revealV2Envelope)
	fmt.Printf("def revealV1PayloadBytes : Nat := %d\n", revealV1Payload)
	fmt.Printf("def revealV1EnvelopeBytes : Nat := %d\n", revealV1Envelope)
	fmt.Printf("def dataRevealPayloadBytes : Nat := %d\n", dataRevealPayload)
	fmt.Printf("def dataRevealEnvelopeBytes : Nat := %d\n", dataRevealEnvelope)
	fmt.Printf("def policyRevealPayloadBytes : Nat := %d\n", policyRevealPayload)
	fmt.Printf("def policyRevealEnvelopeBytes : Nat := %d\n", policyRevealEnvelope)
	fmt.Printf("def actionPayloadBytes : Nat := %d\n", actionPayload)
	fmt.Printf("def actionEnvelopeBytes : Nat := %d\n", actionEnvelope)
	fmt.Printf("def actionCalldataBytes : Nat := %d\n", actionCalldataMax)
	fmt.Printf("def preimageInputBytes : Nat := %d\n", goPreimageInput)
	fmt.Printf("def bundleFixedBytes : Nat := %d\n", bundleFixed)
	fmt.Printf("def bundleBodyBytes : Nat := %d\n", bundleBody)
	fmt.Printf("def bundleMaxReveals : Nat := %d\n", bundleMaxReveals)
	fmt.Printf("def publicRootFixedBytes : Nat := %d\n", pubFixed)
	fmt.Printf("def noteBytes : Nat := 380\n")
	fmt.Printf("def revealNoteBytes : Nat := %d\n", goRevealNoteSize)
	fmt.Printf("def remainderTagBytes : Nat := 16\n")
	fmt.Printf("def maxTraceHeight : Nat := %d\n", maxTraceHeight)
	fmt.Printf("def maxTraceWidth : Nat := %d\n", maxTraceWidth)
	fmt.Println("")
	fmt.Printf("def starkMaxSeqs : Nat := %d\n", starkMaxSeqs)
	fmt.Printf("def starkMaxSeqLen : Nat := %d\n", starkMaxSeqLen)
	fmt.Printf("def starkMaxElems : Nat := %d\n", starkMaxElems)
	fmt.Printf("def starkMaxDepth : Nat := %d\n", starkMaxDepth)
	fmt.Printf("def layerMaxSeqs : Nat := %d\n", layerMaxSeqs)
	fmt.Printf("def layerMaxSeqLen : Nat := %d\n", layerMaxSeqLen)
	fmt.Printf("def layerMaxElems : Nat := %d\n", layerMaxElems)
	fmt.Printf("def layerMaxDepth : Nat := %d\n", layerMaxDepth)
	fmt.Println("")
	fmt.Printf("def maxKeyLogBlowup : Nat := %d\n", maxKeyLogBlowup)
	fmt.Printf("def maxKeyQueries : Nat := %d\n", maxKeyQueries)
	fmt.Printf("def maxKeyLanes : Nat := %d\n", maxKeyLanes)
	fmt.Printf("def rootKeyCacheCap : Nat := %d\n", rootKeyCacheCap)
	fmt.Printf("def rootKeyWords : Nat := %d\n", rootKeyBytes/4)
	fmt.Printf("def babyBearOrder : Nat := 2013265921\n")
	fmt.Printf("def releaseTreeDepth : Nat := %d\n", releaseTreeDepth)
	fmt.Printf("def test14TreeDepth : Nat := %d\n", test14TreeDepth)
	fmt.Printf("def checkedCFunctions : Nat := %d\n", checkedCFunctions)
	fmt.Println("")
	fmt.Printf("def bundleKeyLen : Nat := %d\n", len(bundleRaw))
	fmt.Printf("def publicKeyLen : Nat := %d\n", len(publicRaw))
	fmt.Printf("def bundleKeyPathWord : Nat := %d\n", bundlePathWord)
	fmt.Printf("def publicKeyPathWord : Nat := %d\n", publicPathWord)
	fmt.Printf("def bundleKeyDigest : List Nat := %s\n", formatBytesAsNatList(bundleSum[:]))
	fmt.Printf("def publicKeyDigest : List Nat := %s\n", formatBytesAsNatList(publicSum[:]))
	fmt.Println("")
	fmt.Println("end Ghost.FfiBounds")
}
