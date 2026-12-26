// Translate the byte copies of the pinned node. The inputs are parsed as
// data. Any changed file or unsupported operation needs a fresh review.
package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

func declaration(f *ast.File, key string) ast.Expr {
	for _, d := range f.Decls {
		g, ok := d.(*ast.GenDecl)
		if !ok || (g.Tok != token.CONST && g.Tok != token.VAR) {
			continue
		}
		for _, spec := range g.Specs {
			v := spec.(*ast.ValueSpec)
			if len(v.Names) == 1 && v.Names[0].Name == key && len(v.Values) == 1 {
				return v.Values[0]
			}
		}
	}
	panic("missing declaration " + key)
}

func number(literal string) uint64 {
	v, err := strconv.ParseUint(literal, 0, 64)
	if err != nil {
		panic(err)
	}
	return v
}

func value(f *ast.File, k string) int {
	return int(number(text(declaration(f, k))))
}

func define(dir, file, k string) int {
	b, err := os.ReadFile(filepath.Join(dir, "ghostverifier", file))
	if err != nil {
		panic(err)
	}
	m := regexp.MustCompile("(?m)^#define "+k+" (0x[0-9A-Fa-f]+)$").FindAllStringSubmatch(string(b), -1)
	if len(m) != 1 {
		panic("missing or ambiguous header definition " + k)
	}
	return int(number(m[0][1]))
}

func method(f *ast.File, receiver, name string) body {
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if ok && fn.Recv != nil && fn.Name.Name == name && text(fn.Recv.List[0].Type) == receiver {
			return fn.Body.List
		}
	}
	panic("missing " + receiver + "." + name)
}

// Check the two overloads separately. Every statement about the marker,
// amount, fee or recipient must use the corresponding decoded field.
func checkInputs(r *ast.File) {
	method(r, "*Reveal", "VerifyInputs").exact(
		"out, fee := new(uint256.Int), new(uint256.Int)",
		"if r.Out != nil { out.Set(r.Out) }",
		"if r.Fee != nil { fee.Set(r.Fee) }",
		"return &VerifyInputs{Kind: ghosttree.Coin, Purpose: purposeReveal, Version: r.Version, Binding: r.BindingDigest(chainID, genesis), ChainID: chainID, Domain: genesis, Root: r.Root, Marker: r.Marker, Remainder: r.Remainder, Recipient: r.Recipient, Out: out, Fee: fee, Note: r.Note, RemainderTag: r.RemainderTag}",
	)
	method(r, "*DataReveal", "VerifyInputs").exact(
		"fee := new(uint256.Int)",
		"if r.Fee != nil { fee.Set(r.Fee) }",
		"return &VerifyInputs{Kind: ghosttree.Data, Purpose: purpose, Binding: r.BindingDigest(chainID, genesis), ChainID: chainID, Domain: genesis, Root: r.Root, Marker: r.Marker, Recipient: r.Verifier, Out: new(uint256.Int), Fee: fee, Cf: r.Cf}",
	)
	function(r, "verifierProof").exact(
		"if !transfer { return common.CopyBytes(*proof) }",
		"owned := *proof",
		"*proof = nil",
		"return owned",
	)
	function(r, "checkReveal").contains(
		"in := r.VerifyInputs(env.ChainID.Uint64(), env.Genesis)",
		`if err := verifier.VerifyReveal(in, verifierProof(&r.Proof, transfer)); err != nil { return nil, Fee{}, fmt.Errorf("%w: %w", ErrRevealProof, err) }`,
		"return r, fee, nil",
	)
	function(r, "checkRevealFields").contains(
		"fee, err := env.windowFee(r.Fee, r.Gas())",
		`if !env.rootEligible(ghosttree.Coin, r.Root) { return Fee{}, RevealState, fmt.Errorf("%w: %x", ErrRevealRoot, r.Root) }`,
	)
	function(r, "checkDataReveal").contains(
		"fee, err := env.windowFee(r.Fee, GasData)",
		`if fee.Total.Gt(DataReserve) { return nil, 0, Fee{}, fmt.Errorf("%w: %w: fee %v, reserve %v", ErrDataRevealFee, ErrDataRevealFeeAboveReserve, fee.Total, DataReserve) }`,
		"purpose, err := r.purpose()",
		"in := r.VerifyInputs(purpose, chainID, env.Genesis)",
		`if !env.rootEligible(ghosttree.Data, r.Root) { return nil, 0, Fee{}, fmt.Errorf("%w: %x", ErrDataRevealRoot, r.Root) }`,
		`if err := verifier.VerifyReveal(in, verifierProof(&r.Proof, transfer)); err != nil { return nil, 0, Fee{}, fmt.Errorf("%w: %w", ErrDataRevealProof, err) }`,
		"return r, purpose, fee, nil",
	)
}

func checkApply(r, priv *ast.File) {
	function(priv, "readAmount").contains("for _, b := range w[:20] { if b != 0 { return nil, ErrAmountRange } }",
		"return new(uint256.Int).SetBytes(w), nil")
	function(priv, "amountWord").exact("w := v.Bytes32()", "return w[:]")
	function(r, "matchFee").contains("if cur.Total.Eq(paid) { return cur, nil }", "if prev.Total.Eq(paid) { return prev, nil }")
	function(r, "windowFee").contains("fee, err := env.matchFee(paid, gas)",
		"split, err := fee.CoverGas(env.Header.BaseFee, gas)", "return split, nil")
	function(priv, "CoverGas").contains("if b.Lt(f.Price) { b = f.Price }",
		"burn, overflow := new(uint256.Int).MulOverflow(uint256.NewInt(gas), b)",
		`if overflow || burn.Gt(f.Total) { return Fee{}, fmt.Errorf("%w: base fee %v, fee %v", ErrRevealCover, beta, f.Total) }`,
		"out := f", "out.Burn = burn", "out.Tip = new(uint256.Int).Sub(f.Total, burn)", "return out, nil")
	function(r, "applyCheckedReveal").contains(
		"res, err := ghosttree.AppendTagged(st, ghosttree.Coin, height, r.Remainder, r.RemainderTag)",
		"appended, err := ghosttree.GlobalPositionOf(res)",
		"if err := addTotal(st, SlotTotalOut, new(uint256.Int).Add(r.Out, r.Fee)); err != nil { return fail(err) }",
		"st.AddBalance(r.Recipient, r.Out)", "st.AddBalance(env.Header.Coinbase, fee.Tip)",
		"data = append(data, loc...)", "data = append(data, r.Remainder[:]...)",
		"data = append(data, r.noteBytes()...)", "data = append(data, r.Recipient[:]...)", "data = append(data, amountWord(r.Out)...)",
		"st.AddLog(&types.Log{Address: ghosttree.TreeAccount(ghosttree.Coin), Topics: []common.Hash{ghosttree.K(TagRevealReceipt), r.Marker}, Data: data, BlockNumber: height})",
	)
	function(r, "ApplyDataReveal").contains(
		"if err := addTotal(st, SlotTotalOut, DataReserve); err != nil { st.RevertToSnapshot(snap) return err }",
		"st.AddBalance(env.Header.Coinbase, fee.Tip)", "data = append(data, purpose)", "data = append(data, r.Verifier[:]...)",
		"st.AddLog(&types.Log{Address: ghosttree.TreeAccount(ghosttree.Data), Topics: []common.Hash{ghosttree.K(TagDataRevealReceipt), r.Marker}, Data: data, BlockNumber: env.Header.Number.Uint64()})",
	)
}

// A slice of one source. Network bytes are chain ID followed by genesis.
// The context is root, marker set root, verifier, challenge, fingerprint.
type span struct {
	source      string
	start, size int
}

func expect(got, want string) {
	if got != want {
		panic(fmt.Sprintf("expected %s, got %s", want, got))
	}
}

func readFields(r *ast.File, data bool, end, note, tag int) map[string]span {
	name := "DecodeReveal"
	if data {
		name = "DecodeDataReveal"
	}
	fn := function(r, name)
	fn.contains("p := envelope[1:]", "return r, nil")
	fields := make(map[string]span)
	off := func(s string) int {
		switch s {
		case "offNote":
			return note
		case "offNote + 32":
			return note + 32
		case "offRemainderTag":
			return tag
		case "":
			return end
		default:
			return 1 + value(r, s)
		}
	}
	add := func(k string, n ast.Expr) {
		sl := n.(*ast.SliceExpr)
		expect(text(sl.X), "p")
		if sl.Low == nil || sl.Slice3 {
			panic("unexpected slice")
		}
		first, last := off(text(sl.Low)), end
		if sl.High != nil {
			last = off(text(sl.High))
		}
		if _, exists := fields[k]; exists || first >= last || last > end {
			panic("unexpected slice for " + k)
		}
		fields[k] = span{"envelope", first, last - first}
	}
	var obj *ast.CompositeLit
	for _, s := range fn {
		if st, ok := s.(*ast.AssignStmt); ok && text(st.Lhs[0]) == "r" {
			obj = st.Rhs[0].(*ast.UnaryExpr).X.(*ast.CompositeLit)
		}
		if guard, ok := s.(*ast.IfStmt); ok && guard.Init != nil {
			a := guard.Init.(*ast.AssignStmt)
			call := a.Rhs[0].(*ast.CallExpr)
			expect(text(call.Fun), "readAmount")
			expect(text(guard.Cond), "err != nil")
			key := capture(a.Lhs[0], `r\.(Out|Fee)`)
			add(key, call.Args[0])
		}
	}
	for _, v := range obj.Elts {
		f := v.(*ast.KeyValueExpr)
		name := text(f.Key)
		call := f.Value.(*ast.CallExpr)
		switch name {
		case "Version":
			expect(text(f.Value), "binary.BigEndian.Uint16(p[offVersion:])")
			continue
		case "ChainID":
			expect(text(f.Value), "binary.BigEndian.Uint64(p[offChainID:])")
			continue
		case "Proof":
			expect(text(call.Fun), "common.CopyBytes")
		case "Recipient", "Verifier":
			expect(text(call.Fun), "common.BytesToAddress")
		default:
			expect(text(call.Fun), "common.BytesToHash")
		}
		add(name, call.Args[0])
	}
	if data {
		fn.contains(`if len(envelope) != types.GhostDataRevealEnvelopeSize || envelope[0] != types.GhostDataRevealTxType { return nil, fmt.Errorf("%w: %d bytes", ErrDataRevealLength, len(envelope)) }`,
			"copy(r.Note[:], p[offNote+32:])",
			`if r.Version != Version { return nil, fmt.Errorf("%w: %d", ErrDataRevealVersion, r.Version) }`)
	} else {
		fn.contains("want := RevealVersion",
			`if want == RevealVersionV1 { copy(r.Note[:], p[offNote:]) } else { copy(r.Note[:], p[offNote:offRemainderTag]) copy(r.RemainderTag[:], p[offRemainderTag:]) }`,
			`if r.Version != want { return nil, fmt.Errorf("%w: %d in an envelope of %d bytes", ErrRevealVersion, r.Version, len(envelope)) }`)
		branch := fn[4].(*ast.IfStmt).Else.(*ast.BlockStmt)
		for i, k := range []string{"Note", "RemainderTag"} {
			call := branch.List[i].(*ast.ExprStmt).X.(*ast.CallExpr)
			expect(text(call.Args[0]), "r."+k+"[:]")
			add(k, call.Args[1])
		}
	}
	return fields
}

// Extract the sequence from the actual append statements. Check the
// encoding used for each field before resolving the source of its bytes.
func appends(code body, fields map[string][]span) []span {
	var out []span
	for i, s := range code {
		var call *ast.CallExpr
		if i == len(code)-1 {
			call = s.(*ast.ReturnStmt).Results[0].(*ast.CallExpr)
		} else {
			a := s.(*ast.AssignStmt)
			expect(text(a.Lhs[0]), "b")
			call = a.Rhs[0].(*ast.CallExpr)
		}
		expect(text(call.Fun), "append")
		expect(text(call.Args[0]), "b")
		for _, arg := range call.Args[1:] {
			k := text(arg)
			slice := fields[k]
			if len(slice) == 0 {
				panic("unsupported append " + k)
			}
			length := 0
			for _, v := range slice {
				if v.size <= 0 {
					panic("empty field in " + k)
				}
				length += v.size
			}
			if (length > 1) != call.Ellipsis.IsValid() {
				panic("unexpected append width for " + k)
			}
			out = append(out, slice...)
			delete(fields, k)
		}
	}
	if len(fields) != 0 {
		panic("missing append")
	}
	return out
}

func checkVerifier(v *ast.File) {
	function(v, "ghostChainParams").exact("return ghostChainParamsVersion(in, Version)")
	function(v, "ghostChainParamsVersion").exact(
		"b := make([]byte, 0, ghostChainParamsBytes)",
		"b = binary.BigEndian.AppendUint64(b, in.ChainID)",
		"b = binary.BigEndian.AppendUint16(b, version)",
		"return append(b, in.Domain[:]...)")
	function(v, "DefaultVerifier").exact("return ghostVerifier{}")
	check := function(v, "VerifyReveal")
	sw := check[4].(*ast.SwitchStmt)
	expect(text(sw.Body.List[0]), "case in.Kind == ghosttree.Coin && in.Purpose == PurposeReveal && in.Version == RevealVersionV1: var err error if statement, err = ghostCoinStatement(in); err != nil { return err } verify = func(p, s, q *C.uint8_t, pl, sl, ql C.size_t) C.int32_t { return C.ghost_verify_coin_reveal(p, pl, s, sl, q, ql) }")
	expect(text(sw.Body.List[2]), `case in.Kind == ghosttree.Coin && in.Purpose == PurposeReveal: return fmt.Errorf("%w: %w: ordinary reveal version %d", ErrProofStatement, ErrStatementUnsupported, in.Version)`)
	expect(text(sw.Body.List[1]), "case in.Kind == ghosttree.Coin && in.Purpose == PurposeReveal && in.Version == RevealVersion: statement, version = ghostCoinStatementV2(in), RevealVersion verify = func(p, s, q *C.uint8_t, pl, sl, ql C.size_t) C.int32_t { return C.ghost_verify_coin_reveal_v2(p, pl, s, sl, q, ql) }")
	expect(text(sw.Body.List[9]), "case in.Kind == ghosttree.Data && (in.Purpose == PurposeReveal || in.Purpose == PurposeRevoke): statement = ghostDataStatement(in) verify = func(p, s, q *C.uint8_t, pl, sl, ql C.size_t) C.int32_t { return C.ghost_verify_data_reveal(p, pl, s, sl, q, ql) }")
	check.contains("version := Version",
		"params := ghostChainParamsVersion(in, version)",
		"status := verify((*C.uint8_t)(unsafe.Pointer(&params[0])), (*C.uint8_t)(unsafe.Pointer(&statement[0])), (*C.uint8_t)(unsafe.Pointer(&proof[0])), C.size_t(len(params)), C.size_t(len(statement)), C.size_t(len(proof)))",
		`switch status { case C.GHOST_PROOFS_ACCEPTED: return nil default: return fmt.Errorf("%w: %s", ErrProofRejected, ghostStatusName(status)) }`)
	function(v, "VerifyHold").contains(
		"params := ghostChainParams(&VerifyInputs{ChainID: in.ChainID, Domain: in.Domain})",
		"ctx := ghostHoldContext(in)",
		"status := C.ghost_verify_hold((*C.uint8_t)(unsafe.Pointer(&params[0])), C.size_t(len(params)), (*C.uint8_t)(unsafe.Pointer(&ctx[0])), C.size_t(len(ctx)), (*C.uint8_t)(unsafe.Pointer(&proof[0])), C.size_t(len(proof)))",
		"if status == C.GHOST_PROOFS_ACCEPTED { return nil }")
}

func emit(b *strings.Builder, name string, fields []span) {
	fmt.Fprintf(b, "\ndef %sArgument (i : Nat) : Source :=\n", name)
	at := 0
	for _, f := range fields {
		fmt.Fprintf(b, "  if i < %d then .%s ", at+f.size, f.source)
		if f.source == "constant" || f.source == "purpose" {
			fmt.Fprintf(b, "%d else\n", f.start)
		} else {
			fmt.Fprintf(b, "(%d + (i - %d)) else\n", f.start, at)
		}
		at += f.size
	}
	fmt.Fprintf(b, "  .missing\n\ndef %sSize : Nat := %d\n", name, at)
}

// The specification checker requires both ordinary versions and recomputes
// the two current rows. Check that contract at the node's actual selectors.
// These checks do not extend the ordinary v2 proof to a v1 witness.
func checkOrdinaryVersions(r, priv, types *ast.File) {
	if value(priv, "RevealVersionV1") != 1 || value(priv, "Version") != 1 ||
		value(priv, "RevealVersion") != 2 || value(priv, "SaltedCommitVersion") != 3 ||
		value(priv, "RevealNoteSize") != 156 || value(r, "ProofSize") != 1_638_400 {
		panic("ordinary reveal version or note contract changed")
	}
	if value(types, "GhostRevealV1PayloadSize") != 1_638_746 || value(types, "GhostRevealV1Gas") != 26_333_252 ||
		value(types, "GhostRevealPayloadSize") != 1_638_986 || value(types, "GhostRevealGas") != 26_614_792 {
		panic("ordinary reveal size or gas contract changed")
	}
	expect(text(declaration(r, "EnvelopeSizeV1")), "types.GhostRevealV1EnvelopeSize")
	expect(text(declaration(types, "GhostRevealV1EnvelopeSize")), "1 + GhostRevealV1PayloadSize")
	expect(text(declaration(priv, "GasPrivV1")), "types.GhostRevealV1Gas")
	expect(text(declaration(priv, "GasPriv")), "types.GhostRevealGas")
	method(r, "*Reveal", "Gas").exact("if r.IsV1() { return GasPrivV1 }", "return GasPriv")
	function(r, "DecodeReveal").contains(
		"want := RevealVersion",
		`switch { case len(envelope) == 0 || envelope[0] != types.GhostRevealTxType: return nil, fmt.Errorf("%w: %d bytes", ErrRevealLength, len(envelope)) case len(envelope) == EnvelopeSize: case len(envelope) == EnvelopeSizeV1: want = RevealVersionV1 default: return nil, fmt.Errorf("%w: %d bytes", ErrRevealLength, len(envelope)) }`,
		"if !r.IsV1() && r.RemainderTag.IsZero() { return nil, ErrRevealTag }")
}

func projectWire(dir string, r, tree, markers *ast.File, path string) {
	priv := read(dir, "core/ghostpriv/ghostpriv.go", "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf")
	v := read(dir, "core/ghostpriv/verifier_cgo.go", "70c59db3140da3632bf59efa3630ad3bd6630a48762afe2950bc35acbe9d5573")
	pages := read(dir, "core/ghosttree/pages.go", "6547095630617eb764ae6636eaf749ac3e1bf8cb5444ceffd8b33c77f6d48f2d")
	commit := read(dir, "core/ghostpriv/commit.go", "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958")
	lookup := read(dir, "core/ghosttree/lookup.go", "aabeee3101f4a43bd398147395cc05bc9d8fca862e240340ebac99dbbff64fcd")
	types := read(dir, "core/types/tx_ghost_private.go", "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974")
	escrow := read(dir, "core/ghostpriv/escrow.go", "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14")
	function(escrow, "amountOrZero").exact("if v == nil { return new(uint256.Int) }", "return v")
	method(r, "*Reveal", "IsV1").exact("return r.Version == RevealVersionV1")
	method(r, "*Reveal", "noteBytes").exact("if r.IsV1() { return r.Note[:RevealNoteSize] }", "return r.Note[:]")
	checkOrdinaryVersions(r, priv, types)
	checkInputs(r)
	checkApply(r, priv)
	checkVerifier(v)
	expect(text(declaration(r, "offNote")), "offProof + ProofSize")
	expect(text(declaration(r, "offRemainderTag")), "offNote + NoteSize")
	expect(text(declaration(priv, "NoteSize")), "ghosttree.NoteBytes")
	expect(text(declaration(commit, "LookupTagSize")), "ghosttree.LookupTagSize")
	expect(text(declaration(r, "purposeReveal")), "PurposeReveal")
	expect(text(declaration(r, "EnvelopeSize")), "types.GhostRevealEnvelopeSize")
	expect(text(declaration(types, "GhostRevealEnvelopeSize")), "1 + GhostRevealPayloadSize")
	expect(text(declaration(types, "GhostDataRevealEnvelopeSize")), "1 + GhostDataRevealPayloadSize")
	coinEnd := 1 + value(types, "GhostRevealPayloadSize")
	dataEnd := 1 + value(types, "GhostDataRevealPayloadSize")
	note := 1 + value(r, "offProof") + value(r, "ProofSize")
	tag := note + value(pages, "NoteBytes")
	if tag+value(lookup, "LookupTagSize") != coinEnd {
		panic("unexpected tag size")
	}
	c := readFields(r, false, coinEnd, note, tag)
	d := readFields(r, true, dataEnd, note, tag)
	for _, k := range []string{"Root", "Marker", "Proof", "Fee", "Out"} {
		if c[k] != d[k] {
			panic("inconsistent offset for " + k)
		}
	}
	if c["Recipient"] != d["Verifier"] || c["Remainder"] != d["Purpose"] {
		panic("inconsistent data fields")
	}
	function(r, "purpose").exact(
		`for _, b := range r.Purpose[:31] { if b != 0 { return 0, fmt.Errorf("%w: %x", ErrDataRevealPurpose, r.Purpose) } }`,
		`switch p := r.Purpose[31]; p { case PurposeReveal, PurposeRevoke: return p, nil default: return 0, fmt.Errorf("%w: %#x", ErrDataRevealPurpose, p) }`)
	function(r, "checkRevealFields").contains(
		`if env.ChainID == nil || !env.ChainID.IsUint64() || env.ChainID.Uint64() != r.ChainID { return Fee{}, RevealStructural, fmt.Errorf("%w: have %d, chain %v", ErrRevealChainID, r.ChainID, env.ChainID) }`,
		`if need := new(uint256.Int).Add(r.Out, r.Fee); need.Gt(hidden) { return Fee{}, RevealState, fmt.Errorf("%w: out plus fee %v, hidden %v", ErrRevealBackstop, need, hidden) }`)
	function(r, "checkDataReveal").contains(
		`if env.ChainID == nil || !env.ChainID.IsUint64() || env.ChainID.Uint64() != r.ChainID { return nil, 0, Fee{}, fmt.Errorf("%w: have %d, chain %v", ErrDataRevealChainID, r.ChainID, env.ChainID) }`,
		"chainID := env.ChainID.Uint64()",
		`if !r.Out.IsZero() { return nil, 0, Fee{}, fmt.Errorf("%w: out %v", ErrDataRevealShape, r.Out) }`,
		`if DataReserve.Gt(hidden) { return nil, 0, Fee{}, fmt.Errorf("%w: reserve %v, hidden %v", ErrDataRevealBackstop, DataReserve, hidden) }`)
	var b strings.Builder
	b.WriteString(`-- Generated by project-wire.go from the pinned node's ordinary paths.
namespace Ghost.Opening

inductive Source where
  | envelope (i : Nat)
  | network (i : Nat)
  | contextByte (i : Nat)
  | purpose (i : Nat)
  | constant (v : Nat)
  | binding (i : Nat)
  | missing
  deriving DecidableEq

`)
	nat := func(k string, v int) { fmt.Fprintf(&b, "def %s : Nat := %d\n", k, v) }
	for _, k := range []string{"Marker", "Root", "Remainder", "Recipient", "Out", "Fee", "Proof", "Note", "RemainderTag"} {
		nat("node"+k, c[k].start)
		nat("size"+k, c[k].size)
	}
	nat("nodeCf", d["Cf"].start)
	nat("nodePurpose", d["Purpose"].start+31)
	nat("nodeVersion", 1+value(r, "offVersion"))
	nat("nodeChain", 1+value(r, "offChainID"))
	nat("coinVersion", value(priv, "RevealVersion"))
	nat("dataVersion", value(priv, "Version"))
	nat("coinLength", coinEnd)
	nat("dataLength", dataEnd)
	nat("coinType", value(types, "GhostRevealTxType"))
	nat("dataType", value(types, "GhostDataRevealTxType"))
	nat("nodeReserve", int(number(capture(declaration(priv, "DataReserve"), `uint256\.NewInt\(([0-9_]+)\)`))))
	nat("nodeRelease", value(r, "PurposeReveal"))
	nat("nodeRevoke", value(r, "PurposeRevoke"))
	projectLedger(&b, dir, priv, commit, tree, markers, lookup, types)
	nat("proofRelease", define(dir, "ghost_data.h", "GHOST_DATA_PURPOSE_REVEAL"))
	nat("proofRevoke", define(dir, "ghost_data.h", "GHOST_DATA_PURPOSE_REVOKE"))

	coinCode := function(v, "ghostCoinStatementV2")
	coinCode[:1].exact("b := make([]byte, 0, ghostCoinRevealV2)")
	emit(&b, "coin", appends(coinCode[1:], map[string][]span{
		"in.Root[:]": {c["Root"]}, "in.Marker[:]": {c["Marker"]},
		"in.Remainder[:]": {c["Remainder"]}, "in.Note[:]": {c["Note"]},
		"in.Recipient[:]": {c["Recipient"]}, "amountWord(amountOrZero(in.Out))": {c["Out"]},
		"amountWord(amountOrZero(in.Fee))": {c["Fee"]}, "in.RemainderTag[:]": {c["RemainderTag"]},
	}))
	dataCode := function(v, "ghostDataStatement")
	dataCode[:6].exact(
		"fee := in.Fee", "if fee == nil { fee = new(uint256.Int) }",
		"purpose := byte(C.GHOST_DATA_PURPOSE_REVEAL)",
		"if in.Purpose == PurposeRevoke { purpose = C.GHOST_DATA_PURPOSE_REVOKE }",
		"party := common.BytesToHash(in.Recipient[:])",
		"b := make([]byte, 0, ghostDataRevealBytes)")
	emit(&b, "data", appends(dataCode[6:], map[string][]span{
		"purpose":    {{"purpose", d["Purpose"].start + 31, 1}},
		"in.Root[:]": {d["Root"]}, "in.Marker[:]": {d["Marker"]},
		"party[:]":        {{"constant", 0, 32 - d["Verifier"].size}, d["Verifier"]},
		"amountWord(fee)": {d["Fee"]}, "in.Rule[:]": {{"constant", 0, 32}}, "in.Cf[:]": {d["Cf"]},
	}))
	holdCode := function(v, "ghostHoldContext")
	holdCode[:1].exact("b := make([]byte, 0, ghostHoldContextBytes)")
	emit(&b, "hold", appends(holdCode[1:], map[string][]span{
		"C.GHOST_HOLD_TYPE_DATA_V2_0": {{"constant", define(dir, "ghost_hold.h", "GHOST_HOLD_TYPE_DATA_V2_0"), 1}},
		"C.GHOST_HOLD_TYPE_DATA_V2_1": {{"constant", define(dir, "ghost_hold.h", "GHOST_HOLD_TYPE_DATA_V2_1"), 1}},
		"in.Root[:]":                  {{"contextByte", 0, 32}}, "in.MarkerSetRoot[:]": {{"contextByte", 32, 32}},
		"in.Verifier[:]": {{"contextByte", 64, 32}}, "in.Challenge[:]": {{"contextByte", 96, 32}},
		"in.Cf[:]": {{"contextByte", 128, 32}},
	}))
	b.WriteString("\nend Ghost.Opening\n")
	if err := os.WriteFile(path, []byte(b.String()), 0600); err != nil {
		panic(err)
	}
}
