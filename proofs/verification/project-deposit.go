// Check the successful paths from a top-level message to its commitment
// and the deposit log. Signature, gas and chain selection precede them.
package main

import (
	"fmt"
	"go/ast"
	"strings"
)

func projectDeposit(b *strings.Builder, dir string, p, c, l *ast.File) {
	tr := read(dir, "core/state_transition.go", "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032")
	entries := read(dir, "params/ghost/privaccounts.go", "cb2ebd85515b943d94d279374967e9681bd7201eb6fc810dc60e2bbf5132f9f7")
	history := read(dir, "core/ghosttree/history.go", "04dbb2eb83c23183d7c07b0eed2f89155d252d648b9e60dfaaa3a399b9d1986a")
	function(entries, "IsCommitEntry").exact("return addr == CommitEntryAddress || addr == DataCommitEntryAddress")
	method(tr, "*StateTransition", "preCheck").contains(
		"if msg.To != nil && ghost.IsCommitEntry(*msg.To) { if err := st.checkCommit(); err != nil { return err } }")
	method(tr, "*StateTransition", "checkCommit")[4:].exact(
		`if *msg.To == ghost.DataCommitEntryAddress { dataCommit, err := ghostpriv.ParseDataCommit(msg.Data, msg.Value) if err != nil { return fmt.Errorf("%w: address %v", err, msg.From.Hex()) } st.dataCommit = dataCommit return nil }`,
		"commit, err := ghostpriv.ParseCommit(msg.Data, msg.Value)",
		`if err != nil { return fmt.Errorf("%w: address %v", err, msg.From.Hex()) }`, "st.commit = commit", "return nil")
	paths := method(tr, "*StateTransition", "TransitionDb")[13].(*ast.SwitchStmt)
	if paths.Tag != nil || paths.Init != nil {
		panic("unexpected commit switch")
	}
	for i, item := range []struct{ field, kind string }{{"commit", "Commit"}, {"dataCommit", "DataCommit"}} {
		step := paths.Body.List[i].(*ast.CaseClause)
		if len(step.List) != 1 {
			panic("unexpected commit case")
		}
		expect(text(step.List[0]), "st."+item.field+" != nil")
		body(step.Body).exact("st.state.SetNonce(msg.From, st.state.GetNonce(msg.From)+1)",
			"if err := ghostpriv.Apply"+item.kind+"(st.state, st.evm.Context.BlockNumber.Uint64(), msg.From, st."+item.field+"); err != nil { return nil, err }")
		parse := function(c, "Parse"+item.kind)
		parse[:5].exact("f, salt, note, tag, err := parseCommitData(data)",
			"if err != nil { return nil, err }",
			"c := &"+item.kind+"{F: f, Note: note, Salt: salt, Tag: tag}",
			"if c.F == (common.Hash{}) { return nil, ErrCommitZeroF }",
			"if c.Tag.IsZero() { return nil, ErrCommitLookupTag }")
	}
	function(c, "parseCommitData").exact("var version uint16",
		"if len(data) >= 2 { version = binary.BigEndian.Uint16(data[:2]) }",
		"switch { case len(data) == SaltedCommitDataSize && version == SaltedCommitVersion: salt = new([SaltSize]byte) "+
			"copy(salt[:], data[34:34+SaltSize]) copy(note[:], data[34+SaltSize:34+SaltSize+NoteSize]) copy(tag[:], data[34+SaltSize+NoteSize:]) "+
			`default: return common.Hash{}, nil, note, tag, fmt.Errorf("%w: %d bytes", ErrCommitData, len(data)) }`,
		"return common.BytesToHash(data[2:34]), salt, note, tag, nil")
	method(l, "LookupTag", "IsZero").exact("return t == LookupTag{}")
	expect(text(declaration(c, "SaltedCommitDataSize")), "2 + 32 + SaltSize + NoteSize + LookupTagSize")
	expect(text(declaration(p, "SaltSize")), "ghosttree.SaltBytes")
	expect(text(declaration(p, "VMax")), "new(uint256.Int).Sub(new(uint256.Int).Lsh(uint256.NewInt(1), 96), uint256.NewInt(1))")
	function(c, "ParseCommit")[5:].exact("if value == nil || value.Sign() <= 0 { return nil, ErrCommitAmount }",
		"v, overflow := uint256.FromBig(value)", "if overflow || v.Gt(VMax) { return nil, ErrCommitAmount }", "c.Value = v", "return c, nil")
	function(c, "ParseDataCommit")[5:].exact(
		`if value == nil || value.Cmp(DataReserve.ToBig()) != 0 { return nil, fmt.Errorf("%w: %v", ErrDataCommitValue, value) }`, "return c, nil")
	function(c, "appendCommit")[7:].exact(
		"data := make([]byte, 0, 8+32+32+NoteSize+SaltSize)", "data = append(data, loc...)", "data = append(data, leaf[:]...)",
		"data = append(data, amountWord(c.Value)...)", "data = append(data, c.Note[:]...)",
		"if c.Salt != nil { data = append(data, c.Salt[:]...) }",
		"st.AddLog(&types.Log{Address: ghosttree.TreeAccount(ghosttree.Coin), Topics: []common.Hash{ghosttree.K(TagCommitReceipt)}, Data: data, BlockNumber: height})", "return nil")
	function(c, "ApplyDataCommit")[10:].exact(
		"data := make([]byte, 0, 8+32+NoteSize+SaltSize)", "data = append(data, loc...)", "data = append(data, leaf[:]...)",
		"data = append(data, c.Note[:]...)", "if c.Salt != nil { data = append(data, c.Salt[:]...) }",
		"st.AddLog(&types.Log{Address: ghosttree.TreeAccount(ghosttree.Data), Topics: []common.Hash{ghosttree.K(TagDataCommitReceipt)}, Data: data, BlockNumber: height})", "return nil")

	fmt.Fprintf(b, "def commitEntry : Nat := %s\ndef dataEntry : Nat := %s\n",
		address(entries, "CommitEntryAddress"), address(entries, "DataCommitEntryAddress"))
	fmt.Fprintf(b, "def saltWidth : Nat := %d\ndef lookupWidth : Nat := %d\n", value(history, "SaltBytes"), value(l, "LookupTagSize"))
}
