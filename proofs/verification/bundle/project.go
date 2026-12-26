// Verify the selected fee, reservation and rollback paths as source data.
// Emit the schedule used by the numerical model. An edited path requires
// an explicit comparison with the control flow in the Lean definitions.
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
		panic("review fee and reservation mapping for " + name)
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
func decimal(s string) int {
	v, err := strconv.Atoi(strings.ReplaceAll(s, "_", ""))
	if err != nil || v <= 0 {
		panic("expected a positive constant, got " + s)
	}
	return v
}

func multi(s string, pattern string) []string {
	m := regexp.MustCompile("^" + pattern + "$").FindStringSubmatch(s)
	if m == nil {
		panic("review expression " + s)
	}
	return m[1:]
}

func slots(name string) int {
	src, err := os.ReadFile("proofs/src/layers/mod.rs")
	if err != nil {
		panic(err)
	}
	found := regexp.MustCompile("(?m)^pub const "+name+"[: ]+usize = ([0-9]+);$").FindAllSubmatch(src, -1)
	if len(found) != 1 {
		panic("review root slot count " + name)
	}
	return decimal(string(found[0][1]))
}

// Project the ownership argument at every entry point. A check returns a
// proof to its caller. Application consumes only the decoded state fields.
func proofSchedule(reveal, bundle source) string {
	policy := read("core/ghostpriv/policy_reveal.go", "9c9dd346e22f5da7a858fc6a6bd31dfdbaaa955046e0f61237f72192ffae6f4f")
	common := read("common/bytes.go", "c537238baf74dc4a2953d8f5c8a5b3e9add255cddc6da1cc660aac309e1f7f7e")
	common["CopyBytes"].exact(
		`if b == nil { return nil }`, `copiedBytes = make([]byte, len(b))`, `copy(copiedBytes, b)`, `return`)
	reveal["offNote"].expect(0, "offProof + ProofSize")
	policy["offPolicyNote"].expect(0, "offPolicyProof + ProofSize")
	bundle["offBundleBodies"].expect(0, "offBundleProof + ProofSize")
	for _, d := range []struct {
		code  body
		field string
	}{
		{reveal["DecodeReveal"], "p[offProof:offNote]"},
		{reveal["DecodeDataReveal"], "p[offProof:offNote]"},
		{policy["DecodePolicyReveal"], "p[offPolicyProof:offPolicyNote]"},
		{bundle["DecodeBundle"], "p[offBundleProof:offBundleBodies]"},
	} {
		if strings.Count(strings.Join(d.code, " "), "Proof: common.CopyBytes("+d.field+")") != 1 {
			panic("expected private decoded proof for " + d.field)
		}
	}
	reveal["verifierProof"].exact(
		`if !transfer { return common.CopyBytes(*proof) }`, `owned := *proof`, `*proof = nil`, `return owned`)
	reveal["CheckRevealWithoutProof"].expect(0, `r, err := DecodeReveal(envelope)`)
	reveal["checkReveal"].expect(0, `r, fee, _, err := CheckRevealWithoutProof(st, env, envelope)`)
	reveal["checkReveal"].expect(4, `if err := verifier.VerifyReveal(in, verifierProof(&r.Proof, transfer)); err != nil { return nil, Fee{}, fmt.Errorf("%w: %w", ErrRevealProof, err) }`)
	reveal["checkReveal"].expect(5, `return r, fee, nil`)
	reveal["checkDataReveal"].expect(0, `r, err := DecodeDataReveal(envelope)`)
	reveal["checkDataReveal"].expect(20, `if err := verifier.VerifyReveal(in, verifierProof(&r.Proof, transfer)); err != nil { return nil, 0, Fee{}, fmt.Errorf("%w: %w", ErrDataRevealProof, err) }`)
	reveal["checkDataReveal"].expect(21, `return r, purpose, fee, nil`)
	policy["checkPolicyReveal"].expect(0, `r, err := DecodePolicyReveal(envelope)`)
	policy["checkPolicyReveal"].expect(15, `if err := policyAllowed(st, r.Policy, r.CodeHash, height); err != nil { return nil, Fee{}, err }`)
	policy["checkPolicyReveal"].expect(16, `if err := treeRoom(st, height, r.Remainder); err != nil { return nil, Fee{}, err }`)
	policy["checkPolicyReveal"].expect(17, `if verifier == nil { verifier = DefaultVerifier() }`)
	policy["checkPolicyReveal"].expect(18, `if err := verifier.VerifyReveal(in, verifierProof(&r.Proof, transfer)); err != nil { return nil, Fee{}, fmt.Errorf("%w: %w", ErrPolicyRevealProof, err) }`)
	policy["checkPolicyReveal"].expect(19, `return r, fee, nil`)
	policy["ApplyPolicyReveal"].expect(1, `if err != nil { return err }`)
	policy["ApplyPolicyReveal"].expect(3, `snap := st.Snapshot()`)
	bundle["checkBundle"].expect(0, `b, err := DecodeBundle(envelope)`)
	bundle["checkBundle"].expect(7, `if err := verifyBundleRoot(verifier, b.Inputs(chainID, env.Genesis), &b.Proof, transfer); err != nil { return nil, err }`)
	bundle["checkBundle"].expect(8, `return b, nil`)
	bundle["verifyBundleRoot"].exact(
		`if verifier == nil { verifier = DefaultVerifier() }`,
		`bv, ok := verifier.(BundleVerifier)`,
		`if !ok { return fmt.Errorf("%w: %T", ErrBundleUnsupported, verifier) }`,
		`if err := bv.VerifyBundle(in, verifierProof(proof, transfer)); err != nil { return fmt.Errorf("%w: %w", ErrBundleProof, err) }`,
		`return nil`)
	for _, code := range []body{reveal["ApplyReveal"], reveal["applyCheckedReveal"], reveal["ApplyDataReveal"], policy["ApplyPolicyReveal"], bundle["applyBundle"]} {
		if strings.Contains(strings.Join(code, " "), ".Proof") {
			panic("settlement reads the proof")
		}
	}

	// Both packing and import call applyBundle. The coverage flag is
	// projected separately below and does not choose the proof owner.
	var rows strings.Builder
	for _, r := range []struct {
		route string
		code  body
		call  string
	}{
		{"coinCheck", reveal["CheckReveal"], "return checkReveal(st, env, verifier, envelope"},
		{"coinApply", reveal["ApplyReveal"], "r, fee, err := checkReveal(st, env, verifier, envelope"},
		{"dataCheck", reveal["CheckDataReveal"], "r, purpose, _, err := checkDataReveal(st, env, verifier, envelope"},
		{"dataApply", reveal["ApplyDataReveal"], "r, purpose, fee, err := checkDataReveal(st, env, verifier, envelope"},
		{"policyCheck", policy["CheckPolicyReveal"], "return checkPolicyReveal(st, env, verifier, envelope"},
		{"policyApply", policy["ApplyPolicyReveal"], "r, fee, err := checkPolicyReveal(st, env, verifier, envelope"},
		{"bundleCheck", bundle["CheckBundle"], "return checkBundle(env, verifier, envelope"},
		{"bundleApply", bundle["applyBundle"], "b, err := checkBundle(env, verifier, envelope"},
		{"bundleVerify", bundle["VerifyBundleRoot"], "return verifyBundleRoot(verifier, in, &proof"},
	} {
		mode := multi(r.code[0], regexp.QuoteMeta(r.call)+`, (keepDecodedProof|transferDecodedProof)\)`)[0]
		flag := multi(reveal[mode][0], `(true|false)`)[0]
		fmt.Fprintf(&rows, "  | .%s => %s\n", r.route, flag)
	}
	return rows.String()
}

func (b body) exact(lines ...string) {
	if len(b) != len(lines) {
		panic("changed proof buffer implementation")
	}
	for i, s := range lines {
		b.expect(i, s)
	}
}

func main() {
	fees := read("core/ghostpriv/ghostpriv.go", "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf")
	reveal := read("core/ghostpriv/reveal.go", "737b7ad9d7050d0bfdb645d8c7396c31205bb69efa0813c855f1cc49e2aefc50")
	bundle := read("core/ghostpriv/bundle.go", "27c4c9f95b1d769ed1bc8d4bd56f879dd073744abf413c0eb11b800eaee35a20")
	wire := read("core/types/tx_ghost_bundle.go", "05a356655df43c25d63a1e5e9b3a5a7b40bdc12f398bf8ddedaead0234377646")
	privateTx := read("core/types/tx_ghost_private.go", "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974")
	block := read("params/ghost/gaslimit.go", "f30f16e47b083b8de477922e5837839b28651c104fe08a17154b654fbf43de41")
	processor := read("core/state_processor.go", "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34")
	pool := read("core/gaspool.go", "85e39bf8101ab523d9c65845ffd11e2c74cab7ccddf03c70472243f0191e38d6")
	fees["readAmount"].expect(0, `if len(w) != 32 { return nil, fmt.Errorf("%w: %d bytes", ErrAmountRange, len(w)) }`)
	fees["readAmount"].expect(1, `for _, b := range w[:20] { if b != 0 { return nil, ErrAmountRange } }`)
	fees["readAmount"].expect(2, `return new(uint256.Int).SetBytes(w), nil`)
	fees["CoverGas"].expect(0, `if beta == nil || beta.Sign() < 0 { return Fee{}, ErrBaseFee }`)
	fees["CoverGas"].expect(1, `b, overflow := uint256.FromBig(beta)`)
	fees["CoverGas"].expect(2, `if overflow { return Fee{}, fmt.Errorf("%w: base fee %v", ErrRevealCover, beta) }`)
	fees["CoverGas"].expect(3, `if b.Lt(f.Price) { b = f.Price }`)
	fees["CoverGas"].expect(4, `burn, overflow := new(uint256.Int).MulOverflow(uint256.NewInt(gas), b)`)
	fees["CoverGas"].expect(5, `if overflow || burn.Gt(f.Total) { return Fee{}, fmt.Errorf("%w: base fee %v, fee %v", ErrRevealCover, beta, f.Total) }`)
	fees["CoverGas"].expect(6, `out := f`)
	fees["CoverGas"].expect(7, `out.Burn = burn`)
	fees["CoverGas"].expect(8, `out.Tip = new(uint256.Int).Sub(f.Total, burn)`)
	fees["CoverGas"].expect(9, `return out, nil`)
	fees["WindowFeeGas"].expect(0, `if bRef == nil || bRef.Sign() < 0 { return Fee{}, ErrBaseFee }`)
	fees["WindowFeeGas"].expect(1, `u, overflow := uint256.FromBig(bRef)`)
	fees["WindowFeeGas"].expect(2, `if overflow { return Fee{}, ErrBaseFee }`)
	fees["WindowFeeGas"].expect(3, `var ( eight = uint256.NewInt(8) div = uint256.NewInt(20000) one = uint256.NewInt(1) )`)
	fees["WindowFeeGas"].expect(4, `for range FeeSteps { next, o1 := new(uint256.Int).AddOverflow(u, new(uint256.Int).Div(u, eight)) next, o2 := next.AddOverflow(next, new(uint256.Int).Div(u, div)) next, o3 := next.AddOverflow(next, one) if o1 || o2 || o3 { return Fee{}, ErrBaseFee } u = next }`)
	fees["WindowFeeGas"].expect(5, `base, overflow := new(uint256.Int).MulOverflow(uint256.NewInt(gas), u)`)
	fees["WindowFeeGas"].expect(6, `if overflow { return Fee{}, ErrBaseFee }`)
	fees["WindowFeeGas"].expect(7, `tip := new(uint256.Int).Div(base, uint256.NewInt(10))`)
	fees["WindowFeeGas"].expect(8, `if !new(uint256.Int).Mod(base, uint256.NewInt(10)).IsZero() { tip.AddUint64(tip, 1) }`)
	fees["WindowFeeGas"].expect(9, `total, overflow := new(uint256.Int).AddOverflow(base, tip)`)
	fees["WindowFeeGas"].expect(10, `if overflow { return Fee{}, ErrBaseFee }`)
	fees["WindowFeeGas"].expect(11, `return Fee{Price: u, BasePart: base, Burn: base, Tip: tip, Total: total}, nil`)
	fees["WindowStart"].expect(0, `return h / 4 * 4`)
	wire["GhostBundleGas"].expect(0, `if count <= 0 { return 0 }`)
	wire["GhostBundleGas"].expect(1, `return GhostRevealGas + uint64(count-1)*GhostBundlePerRevealGas`)
	wire["GhostBundleGasCapacity"].expect(0, `if gas < GhostRevealGas { return 0 }`)
	wire["GhostBundleGasCapacity"].expect(1, `count := 1 + (gas-GhostRevealGas)/GhostBundlePerRevealGas`)
	wire["GhostBundleGasCapacity"].expect(2, `return int(min(count, uint64(GhostBundleMaxReveals)))`)
	wire["GhostBundlePayloadSize"].expect(0, `return GhostBundleFixedSize + GhostBundleBodySize*count`)
	wire["count"].expect(0, `if len(tx.Payload) < GhostBundleHeaderSize { return 0 }`)
	wire["count"].expect(1, `return int(binary.BigEndian.Uint16(tx.Payload[10:12]))`)
	wire["gas"].expect(0, `return GhostBundleGas(tx.count())`)
	pool["SubGas"].expect(0, `if uint64(*gp) < amount { return ErrGasLimitReached }`)
	pool["SubGas"].expect(1, `*(*uint64)(gp) -= amount`)
	pool["SubGas"].expect(2, `return nil`)
	pool["Gas"].expect(0, `return uint64(*gp)`)
	pool["SetGas"].expect(0, `*(*uint64)(gp) = gas`)
	reveal["IsV1"].expect(0, `return r.Version == RevealVersionV1`)
	reveal["Gas"].expect(0, `if r.IsV1() { return GasPrivV1 }`)
	reveal["Gas"].expect(1, `return GasPriv`)
	reveal["windowFeeOf"].expect(0, `start := WindowStart(h.Number.Uint64())`)
	reveal["windowFeeOf"].expect(1, `for h.Number.Uint64() > start { if h = env.parent(h); h == nil { return Fee{}, nil, fmt.Errorf("%w: ancestor at height %d", ErrRevealChainInfo, start) } }`)
	reveal["windowFeeOf"].expect(2, `if h.BaseFee == nil { return Fee{}, nil, fmt.Errorf("%w: block %d has no base fee", ErrRevealChainInfo, start) }`)
	reveal["windowFeeOf"].expect(3, `fee, err := WindowFeeGas(h.BaseFee, gas)`)
	reveal["windowFeeOf"].expect(4, `if err != nil { return Fee{}, nil, err }`)
	reveal["windowFeeOf"].expect(5, `return fee, h, nil`)
	reveal["windowFee"].expect(0, `fee, err := env.matchFee(paid, gas)`)
	reveal["windowFee"].expect(1, `if err != nil { return Fee{}, err }`)
	reveal["windowFee"].expect(2, `if env.Header.BaseFee == nil { return Fee{}, fmt.Errorf("%w: %w: including block has no base fee", ErrRevealFee, ErrRevealChainInfo) }`)
	reveal["windowFee"].expect(3, `split, err := fee.CoverGas(env.Header.BaseFee, gas)`)
	reveal["windowFee"].expect(4, `if err != nil { return Fee{}, fmt.Errorf("%w: %w", ErrRevealFee, err) }`)
	reveal["windowFee"].expect(5, `return split, nil`)
	reveal["matchFee"].expect(0, `cur, start, err := env.windowFeeOf(env.Header, gas)`)
	reveal["matchFee"].expect(1, `if err != nil { return Fee{}, fmt.Errorf("%w: %w", ErrRevealFee, err) }`)
	reveal["matchFee"].expect(2, `if cur.Total.Eq(paid) { return cur, nil }`)
	reveal["matchFee"].expect(3, `if start.Number.Sign() == 0 { return Fee{}, fmt.Errorf("%w: have %v, want %v", ErrRevealFee, paid, cur.Total) }`)
	reveal["matchFee"].expect(4, `last := env.parent(start)`)
	reveal["matchFee"].expect(5, `if last == nil { return Fee{}, fmt.Errorf("%w: have %v, want %v: %w: ancestor at height %d", ErrRevealFee, paid, cur.Total, ErrRevealChainInfo, start.Number.Uint64()-1) }`)
	reveal["matchFee"].expect(6, `prev, _, err := env.windowFeeOf(last, gas)`)
	reveal["matchFee"].expect(7, `if err != nil { return Fee{}, fmt.Errorf("%w: have %v, want %v: %w", ErrRevealFee, paid, cur.Total, err) }`)
	reveal["matchFee"].expect(8, `if prev.Total.Eq(paid) { return prev, nil }`)
	reveal["matchFee"].expect(9, `return Fee{}, fmt.Errorf("%w: have %v, want %v or %v", ErrRevealFee, paid, cur.Total, prev.Total)`)
	reveal["checkRevealFields"].expect(2, `fee, err := env.windowFee(r.Fee, r.Gas())`)
	reveal["checkRevealFields"].expect(3, `if err != nil { if errors.Is(err, ErrRevealChainInfo) { return Fee{}, RevealStructural, err } return Fee{}, RevealState, err }`)
	reveal["checkRevealFields"].expect(10, `if need := new(uint256.Int).Add(r.Out, r.Fee); need.Gt(hidden) { return Fee{}, RevealState, fmt.Errorf("%w: out plus fee %v, hidden %v", ErrRevealBackstop, need, hidden) }`)
	reveal["checkRevealFields"].expect(11, `return fee, RevealPassed, nil`)
	reveal["applyCheckedReveal"].expect(1, `snap := st.Snapshot()`)
	reveal["applyCheckedReveal"].expect(2, `fail := func(err error) error { st.RevertToSnapshot(snap) return err }`)
	reveal["applyCheckedReveal"].expect(9, `if err := ghosttree.MarkSpent(st, ghosttree.Coin, height, r.Marker, appended); err != nil { return fail(fmt.Errorf("%w: %w", ErrRevealMarker, err)) }`)
	reveal["applyCheckedReveal"].expect(10, `if err := addTotal(st, SlotTotalOut, new(uint256.Int).Add(r.Out, r.Fee)); err != nil { return fail(err) }`)
	reveal["applyCheckedReveal"].expect(11, `st.AddBalance(r.Recipient, r.Out)`)
	reveal["applyCheckedReveal"].expect(12, `st.AddBalance(env.Header.Coinbase, fee.Tip)`)
	reveal["applyCheckedReveal"].expect(20, `return nil`)
	bundle["DecodeBundleBody"].expect(0, `if len(body) != BundleBodySize { return nil, fmt.Errorf("%w: %d bytes", ErrBundleBody, len(body)) }`)
	bundle["DecodeBundleBody"].expect(4, `if r.Version != RevealVersion { return nil, fmt.Errorf("%w: %w: %d", ErrBundleBody, ErrRevealVersion, r.Version) }`)
	bundle["DecodeBundleBody"].expect(7, `if r.Out, err = readAmount(body[offOut:offFee]); err != nil { return nil, fmt.Errorf("%w: %w: out", ErrBundleBody, ErrRevealAmount) }`)
	bundle["DecodeBundleBody"].expect(8, `if r.Fee, err = readAmount(body[offFee:offProof]); err != nil { return nil, fmt.Errorf("%w: %w: fee", ErrBundleBody, ErrRevealAmount) }`)
	bundle["DecodeBundle"].expect(0, `if len(envelope) < 1+types.GhostBundleFixedSize || envelope[0] != types.GhostBundleTxType { return nil, fmt.Errorf("%w: %d bytes", ErrBundleLength, len(envelope)) }`)
	bundle["DecodeBundle"].expect(1, `p := envelope[1:]`)
	bundle["DecodeBundle"].expect(2, `n := int(binary.BigEndian.Uint16(p[offBundleCount:]))`)
	bundle["DecodeBundle"].expect(3, `if n < 1 || n > BundleMaxReveals { return nil, fmt.Errorf("%w: %d", ErrBundleCount, n) }`)
	bundle["DecodeBundle"].expect(4, `if want := types.GhostBundlePayloadSize(n); len(p) != want { return nil, fmt.Errorf("%w: %d bytes for count %d, want %d", ErrBundleLength, len(envelope), n, want+1) }`)
	bundle["DecodeBundle"].expect(7, `for i := range n { off := offBundleBodies + i*BundleBodySize r, err := DecodeBundleBody(p[off : off+BundleBodySize]) if err != nil { return nil, fmt.Errorf("body %d: %w", i, err) } b.Reveals[i] = r }`)
	bundle["DecodeBundle"].expect(8, `return b, nil`)
	bundle["ApplyBundle"].expect(0, `return applyBundle(st, env, verifier, envelope, false)`)
	bundle["ApplyBundleForPacking"].expect(0, `return applyBundle(st, env, verifier, envelope, true)`)
	bundle["applyBundle"].expect(0, `b, err := checkBundle(env, verifier, envelope, transferDecodedProof)`)
	bundle["applyBundle"].expect(1, `if err != nil { return nil, err }`)
	bundle["applyBundle"].expect(2, `start := st.Snapshot()`)
	bundle["applyBundle"].expect(3, `var skipped []BundleSkip`)
	bundle["applyBundle"].expect(4, `var burned big.Int`)
	bundle["applyBundle"].expect(5, `for i, r := range b.Reveals { snap := st.Snapshot() fee, kind, err := checkRevealFields(st, env, r) if err == nil { err = applyCheckedReveal(st, env, r, fee) kind = RevealState } if err == nil { if requireCoverage { burned.Add(&burned, fee.Burn.ToBig()) } continue } if kind == RevealStructural { st.RevertToSnapshot(start) return nil, fmt.Errorf("reveal %d: %w", i, err) } st.RevertToSnapshot(snap) skipped = append(skipped, BundleSkip{Index: i, Err: err}) }`)
	bundle["applyBundle"].expect(6, `if len(skipped) == len(b.Reveals) { st.RevertToSnapshot(start) return skipped, ErrBundleAllSkipped }`)
	bundle["applyBundle"].expect(7, `if requireCoverage { gas := types.GhostBundleGas(len(b.Reveals)) needed := new(big.Int).Mul(env.Header.BaseFee, new(big.Int).SetUint64(gas)) if burned.Cmp(needed) < 0 { st.RevertToSnapshot(start) return skipped, ErrBundleCoverage } }`)
	bundle["applyBundle"].expect(8, `return skipped, nil`)
	processor["applyGhostBundle"].expect(0, `return applyGhostBundleWith(config, gp, statedb, header, chain, genesis, blockHash, tx, usedGas, ghostpriv.ApplyBundle)`)
	processor["ApplyGhostBundleForPacking"].expect(0, `available := gp.Gas()`)
	processor["ApplyGhostBundleForPacking"].expect(1, `before := statedb.Snapshot()`)
	processor["ApplyGhostBundleForPacking"].expect(2, `receipt, err := applyGhostBundleWith(config, gp, statedb, header, chain, genesis, common.Hash{}, tx, &header.GasUsed, ghostpriv.ApplyBundleForPacking)`)
	processor["ApplyGhostBundleForPacking"].expect(3, `if err != nil { statedb.RevertToSnapshot(before) gp.SetGas(available) }`)
	processor["ApplyGhostBundleForPacking"].expect(4, `return receipt, err`)
	processor["applyGhostBundleWith"].expect(0, `if tx.Type() != types.GhostBundleTxType { return nil, fmt.Errorf("%w: type %#x is not a bundle", types.ErrTxTypeNotSupported, tx.Type()) }`)
	processor["applyGhostBundleWith"].expect(1, `gas := tx.Gas()`)
	processor["applyGhostBundleWith"].expect(2, `if err := gp.SubGas(gas); err != nil { return nil, err }`)
	processor["applyGhostBundleWith"].expect(4, `if _, err := apply(statedb, env, ghostpriv.ActiveVerifier(), tx.GhostBundleEnvelope()); err != nil { return nil, err }`)
	processor["applyGhostBundleWith"].expect(5, `return ghostNativeReceipt(config, statedb, header, blockHash, tx, gas, usedGas), nil`)
	processor["ghostNativeReceipt"].expect(3, `*usedGas += gas`)
	processor["ghostNativeReceipt"].expect(4, `receipt := &types.Receipt{Type: tx.Type(), PostState: root, Status: types.ReceiptStatusSuccessful, CumulativeGasUsed: *usedGas, TxHash: tx.Hash(), GasUsed: gas, EffectiveGasPrice: new(big.Int)}`)
	fees["RevealVersion"].expect(0, "0x0002")
	fees["RevealVersionV1"].expect(0, "0x0001")
	fees["GasPriv"].expect(0, "types.GhostRevealGas")
	fees["FeeSteps"].expect(0, "1")
	bundle["offBundleCount"].expect(0, "10")
	bundle["BundleMaxReveals"].expect(0, "types.GhostBundleMaxReveals")
	bundle["BundleBodySize"].expect(0, "types.GhostBundleBodySize")
	wire["GhostBundleHeaderSize"].expect(0, "2 + 8 + 2")
	wire["GhostBundleFixedSize"].expect(0, "GhostBundleHeaderSize + GhostBundleProofSize")
	size := multi(wire["GhostBundleMaxReveals"][0], `([0-9_]+) \* ([0-9_]+)`)
	gas := multi(wire["GhostBundlePerRevealGas"][0], `([0-9_]+)\*GhostBundleBodySize \+ ([0-9_]+)`)
	fmt.Printf(`import Std

/- Generated from the pinned node by project.go. -/
namespace Ghost.Bundle

def firstGas : Nat := %d
def bodyBytes : Nat := %d
def wireLimit : Nat := %d * %d
def fixedBytes : Nat := 2 + 8 + 2 + %d
def payloadBytes (n : Nat) : Nat := fixedBytes + bodyBytes * n
def rootSlots : Nat := %d * %d
def blockLimit : Nat := %d
def extraGas : Nat := %d * bodyBytes + %d
def reserve (n : Nat) : Nat :=
  if n = 0 then 0 else firstGas + (n - 1) * extraGas
def capacity (room : Nat) : Nat :=
  if room < firstGas then 0 else min (1 + (room - firstGas) / extraGas) wireLimit

def windowStart (h : Nat) : Nat := h / 4 * 4
def price (u : Nat) : Nat := u + u / 8 + u / 20000 + 1
def basePart (u gas : Nat) : Nat := gas * price u
def nominal (base : Nat) : Nat :=
  base / 10 + if base %% 10 = 0 then 0 else 1
def charge (u gas : Nat) : Nat := basePart u gas + nominal (basePart u gas)
def burn (u gas beta : Nat) : Nat := gas * max beta (price u)
def tip (u gas beta : Nat) : Nat := charge u gas - burn u gas beta

namespace Ownership

inductive Route where
  | coinCheck | coinApply | dataCheck | dataApply
  | policyCheck | policyApply | bundleCheck | bundleApply | bundleVerify
  deriving DecidableEq

def proofBytes : Nat := %d
def transfers : Route → Bool
%s
end Ownership

end Ghost.Bundle
`, decimal(privateTx["GhostRevealGas"][0]), decimal(wire["GhostBundleBodySize"][0]), decimal(size[0]), decimal(size[1]), decimal(wire["GhostBundleProofSize"][0]), slots("REVEALS_PER_BATCH"), slots("BATCHES_PER_ROOT"), decimal(block["MaxBlockGasLimit"][0]), decimal(gas[0]), decimal(gas[1]), decimal(reveal["ProofSize"][0]), proofSchedule(reveal, bundle))
}
