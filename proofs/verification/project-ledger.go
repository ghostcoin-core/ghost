// The decoded coin, data and accounting fields on the successful node
// paths. All inputs are pinned Go syntax trees. No node code is executed.
package main

import (
	"fmt"
	"go/ast"
	"strconv"
	"strings"
)

func checkTotals(p, c *ast.File) {
	function(p, "Totals").exact(
		"in = new(uint256.Int).SetBytes32(st.GetState(ghost.PrivTotalsAccount, ghosttree.Slot(SlotTotalIn)).Bytes())",
		"out = new(uint256.Int).SetBytes32(st.GetState(ghost.PrivTotalsAccount, ghosttree.Slot(SlotTotalOut)).Bytes())",
		"return in, out")
	function(p, "Hidden").exact(
		"in, out := Totals(st)",
		`if out.Gt(in) { return nil, fmt.Errorf("%w: total out %v above total in %v", ErrTotals, out, in) }`,
		"return new(uint256.Int).Sub(in, out), nil")
	function(p, "addTotal").contains(
		"key := ghosttree.Slot(slot)",
		"cur := new(uint256.Int).SetBytes32(st.GetState(ghost.PrivTotalsAccount, key).Bytes())",
		"sum, overflow := new(uint256.Int).AddOverflow(cur, v)",
		`if overflow { return fmt.Errorf("%w: slot %d overflows", ErrTotals, slot) }`,
		"st.SetState(ghost.PrivTotalsAccount, key, common.Hash(sum.Bytes32()))", "return nil")
	function(p, "WindowFeeGas").contains(
		"u, overflow := uint256.FromBig(bRef)",
		"var ( eight = uint256.NewInt(8) div = uint256.NewInt(20000) one = uint256.NewInt(1) )",
		"for range FeeSteps { next, o1 := new(uint256.Int).AddOverflow(u, new(uint256.Int).Div(u, eight)) next, o2 := next.AddOverflow(next, new(uint256.Int).Div(u, div)) next, o3 := next.AddOverflow(next, one) if o1 || o2 || o3 { return Fee{}, ErrBaseFee } u = next }",
		"base, overflow := new(uint256.Int).MulOverflow(uint256.NewInt(gas), u)",
		"if overflow { return Fee{}, ErrBaseFee }",
		"tip := new(uint256.Int).Div(base, uint256.NewInt(10))",
		"if !new(uint256.Int).Mod(base, uint256.NewInt(10)).IsZero() { tip.AddUint64(tip, 1) }",
		"total, overflow := new(uint256.Int).AddOverflow(base, tip)",
		"if overflow { return Fee{}, ErrBaseFee }",
		"return Fee{Price: u, BasePart: base, Burn: base, Tip: tip, Total: total}, nil")
	function(p, "WindowStart").exact("return h / 4 * 4")
	function(c, "ApplyCommit").contains(
		`if st.GetBalance(from).Lt(c.Value) { return fmt.Errorf("%w: address %v", ErrCommitFunds, from.Hex()) }`,
		"if err := appendCommit(st, height, c); err != nil { return err }",
		"st.SubBalance(from, c.Value)", "return nil")
	function(c, "appendCommit").contains("leaf := c.Commitment()", "snap := st.Snapshot()",
		"res, err := ghosttree.AppendTagged(st, ghosttree.Coin, height, leaf, c.Tag)",
		"loc, err := receiptLocation(res)",
		"if err := addTotal(st, SlotTotalIn, c.Value); err != nil { st.RevertToSnapshot(snap) return err }",
		"data = append(data, loc...)", "data = append(data, leaf[:]...)",
		"data = append(data, amountWord(c.Value)...)", "data = append(data, c.Note[:]...)",
		"if c.Salt != nil { data = append(data, c.Salt[:]...) }", "return nil")
	function(c, "ApplyDataCommit").contains(
		`if st.GetBalance(from).Lt(DataReserve) { return fmt.Errorf("%w: address %v", ErrCommitFunds, from.Hex()) }`,
		"leaf := c.Commitment()", "snap := st.Snapshot()",
		"res, err := ghosttree.AppendTagged(st, ghosttree.Data, height, leaf, c.Tag)",
		"if err := addTotal(st, SlotTotalIn, DataReserve); err != nil { st.RevertToSnapshot(snap) return err }",
		"st.SubBalance(from, DataReserve)", "return nil")
}

func checkLeaf(p, c, t, m, l *ast.File) {
	function(t, "K").exact("data := make([][]byte, 0, len(inputs)+1)",
		"data = append(data, append([]byte{byte(len(tag))}, tag...))", "data = append(data, inputs...)",
		"return common.BytesToHash(crypto.Keccak256(data...))")
	function(t, "nodeTag").exact("if kind == Data { return TagDataNode }", "return TagCoinNode")
	function(t, "node").exact("return K(nodeTag(kind), []byte{byte(level)}, left[:], right[:])")
	function(c, "commitVersion").exact("if salt != nil { return SaltedCommitVersion }", "return Version")
	for _, name := range []string{"*Commit", "*DataCommit"} {
		method(c, name, "CommitVersion").exact("return commitVersion(c.Salt)")
	}
	method(c, "*Commit", "Commitment").exact("return CommitmentVersion(c.CommitVersion(), c.F, c.Value)")
	method(c, "*DataCommit", "Commitment").exact("return DataCommitmentVersion(c.CommitVersion(), c.F)")
	function(p, "CommitmentVersion").exact("typ := Coin", "if version == SaltedCommitVersion { typ = CoinV2 }",
		"return ghosttree.K(TagCommitment, typ[:], f[:], amountWord(v))")
	function(p, "DataCommitmentVersion").contains(
		"if version == SaltedCommitVersion { return ghosttree.K(TagDataCommitment, DataV2[:], amountWord(DataReserve), f[:]) }")
	expect(text(declaration(t, "Release")), "Params{Depth: releaseDepth}")
	function(t, "capacity").exact("return uint64(1) << p.Depth")
	function(t, "AppendTagged").contains(
		"if err := Release.Check(); err != nil { return AppendResult{}, err }",
		"if leaf == (common.Hash{}) { return AppendResult{}, ErrZeroLeaf }",
		"g, err := nextGlobal(Release, st, kind, height)",
		"res, err := appendLeaf(Release, st, kind, height, leaf)",
		"if err != nil { return AppendResult{}, err }", "return res, nil")
	function(t, "appendLeaf").contains("position := s.count", "cur := leaf",
		"for l := 0; l < p.Depth; l++ { if position>>l&1 == 0 { s.frontier[l] = cur break } cur = node(kind, l, s.frontier[l], cur) }",
		"s.count++", "store(p, st, kind, old, &s)",
		"return AppendResult{Kind: kind, TreeIndex: s.index, Position: uint32(position), Leaf: leaf}, nil")
	function(t, "GlobalPositionOf").exact("return GlobalPosition(res.TreeIndex, res.Position)")
	function(l, "GlobalPosition").exact(
		`if treeIndex > 0xff { return 0, fmt.Errorf("%w: tree index %d", ErrGlobalPosition, treeIndex) }`,
		"g := treeIndex<<32 | uint64(position)",
		`if g > MaxGlobalPosition { return 0, fmt.Errorf("%w: tree %d, position %d", ErrGlobalPosition, treeIndex, position) }`,
		"return g, nil")
	function(m, "planMarker").contains("n, err := s.count()", "return n, s.plan(marker, appended, n)")
	function(p, "receiptLocation").contains(
		"loc := make([]byte, 8)", "binary.BigEndian.PutUint32(loc[:4], uint32(res.TreeIndex))",
		"binary.BigEndian.PutUint32(loc[4:], res.Position)", "return loc, nil")
	expect(text(declaration(c, "topicReveal")), "ghosttree.K(TagRevealReceipt)")
	expect(text(declaration(c, "topicDataReveal")), "ghosttree.K(TagDataRevealReceipt)")
	history := function(c, "HistoryRecords")
	history.contains("leaf := func(kind ghosttree.Kind, data []byte, note []byte) ghosttree.Record { r := ghosttree.Record{Kind: kind, TreeIndex: uint64(binary.BigEndian.Uint32(data[:4])), Position: binary.BigEndian.Uint32(data[4:8]), Leaf: common.BytesToHash(data[8:40])} copy(r.Note[:], note) return r }")
	branches := make(body, 0)
	ast.Inspect(&ast.BlockStmt{List: history}, func(n ast.Node) bool {
		if clause, ok := n.(*ast.CaseClause); ok {
			branches = append(branches, clause)
		}
		return true
	})
	branches.contains(
		"case l.Address == coinAccount && topic == topicReveal && len(l.Topics) == 2 && len(d) == revealLogSize: out = append(out, leaf(ghosttree.Coin, d, d[40:40+NoteSize])) out = append(out, ghosttree.Record{Kind: ghosttree.CoinMarkers, Leaf: l.Topics[1]})",
		"case l.Address == dataAccount && topic == topicDataReveal && len(l.Topics) == 2 && len(d) == 1+20: out = append(out, ghosttree.Record{Kind: ghosttree.DataMarkers, Leaf: l.Topics[1]})")
}

func checkIndex(m, ix *ast.File) {
	function(m, "markerSpec").exact("if kind == Data { return dataMarkerSpec }", "return coinMarkerSpec")
	for name, layout := range map[string]string{"coinMarkerSpec": "layoutCoinMarker", "dataMarkerSpec": "layoutMarker"} {
		spec := declaration(m, name).(*ast.CallExpr)
		expect(text(spec.Fun), "newSetSpec")
		fields := make(map[string]string)
		for _, field := range spec.Args[0].(*ast.CompositeLit).Elts {
			kv := field.(*ast.KeyValueExpr)
			fields[text(kv.Key)] = text(kv.Value)
		}
		expect(fields["layout"], layout)
		expect(fields["sequential"], "true")
		if layout == "layoutMarker" {
			expect(fields["account"], "func() common.Address { return ghost.DataMarkerAccount }")
			expect(fields["leafTag"], "TagMarkerSetLeaf")
			expect(fields["nodeTag"], "TagMarkerSetNode")
		} else {
			expect(fields["account"], "func() common.Address { return ghost.CoinMarkerAccount }")
			expect(fields["leafTag"], "TagCoinMarkerSetLeaf")
			expect(fields["nodeTag"], "TagCoinMarkerSetNode")
			expect(fields["sentinelX"], "NoGlobalPosition")
		}
	}
	function(m, "verifyMarkerAbsence").exact(
		"if marker == (common.Hash{}) { return false }",
		"low, _, got, ok := sp.foldWitness(witness)",
		"if !ok || got != root { return false }",
		"if bytes.Compare(low.key[:], marker[:]) >= 0 { return false }",
		"return low.nextKey == (common.Hash{}) || bytes.Compare(marker[:], low.nextKey[:]) < 0")
	function(m, "VerifyCoinMarker").exact("if marker == (common.Hash{}) { return false }",
		"l, _, got, ok := coinMarkerSpec.foldWitness(witness)",
		"return ok && got == root && l.key == marker && l.extra == appended")
	function(ix, "fields").contains("b := make([]byte, 0, 64+markerIndexSize)",
		"b = append(b, l.key[:]...)", "b = append(b, l.nextKey[:]...)",
		"return append(b, index5(l.nextIndex)...)")
	expect(text(function(ix, "fields")[0].(*ast.SwitchStmt).Body.List[1]),
		"case layoutCoinMarker: b := make([]byte, 0, 64+2*markerIndexSize) b = append(b, l.key[:]...) b = append(b, l.nextKey[:]...) b = append(b, index5(l.nextIndex)...) return append(b, index5(l.extra)...)")
	function(ix, "hashLeaf").exact("return K(sp.leafTag, sp.fields(l))")
	function(ix, "hashNode").exact("return K(sp.nodeTag, []byte{byte(level)}, left[:], right[:])")
	function(ix, "index5").exact("return []byte{byte(v >> 32), byte(v >> 24), byte(v >> 16), byte(v >> 8), byte(v)}")
	function(ix, "foldWitness").contains(
		"cur := sp.hashLeaf(l)",
		"for level := 0; level < MarkerSetDepth; level++ { h := common.BytesToHash(sib[32*level : 32*level+32]) if pos>>level&1 == 1 { cur = sp.hashNode(level, h, cur) } else { cur = sp.hashNode(level, cur, h) } }",
		"return l, pos, cur, true")
	// The paired path model in writes/ relies on these exact storage reads,
	// first-write ordering and loop boundaries, including zero-slot fallback.
	expect(text(declaration(ix, "MarkerSetDepth")), "40")
	expect(text(declaration(ix, "markerSetCapacity")), "uint64(1) << MarkerSetDepth")
	function(ix, "newSetSpec").exact(
		"sp.countSlot = K(sp.slotTag, []byte{keyCount})",
		"sp.rootSlot = K(sp.slotTag, []byte{keyIndexRoot})",
		"for level := range sp.firstNodes { for i := range sp.firstNodes[level] { sp.firstNodes[level][i] = sp.nodeSlot(level, uint64(i)) } }",
		"for id := range sp.firstBranches { for field := range sp.firstBranches[id] { sp.firstBranches[id][field] = sp.branchSlot(uint64(id), byte(field)) } }",
		"sp.zeros = make([]common.Hash, MarkerSetDepth+1)",
		"sp.sentinel = make([]common.Hash, MarkerSetDepth+1)",
		"sp.zeros[0], sp.sentinel[0] = EmptyLeaf, sp.hashLeaf(setLeaf{extra: sp.sentinelX})",
		"for l := 0; l < MarkerSetDepth; l++ { sp.zeros[l+1] = sp.hashNode(l, sp.zeros[l], sp.zeros[l]) sp.sentinel[l+1] = sp.hashNode(l, sp.sentinel[l], sp.zeros[l]) }",
		"return &sp")
	function(ix, "newISet").exact(
		"return &iset{sp: sp, st: st}")
	function(ix, "countKey").exact(
		"return s.sp.countSlot")
	function(ix, "leafKey").exact(
		"return K(s.sp.slotTag, []byte{keyLeaf}, index5(pos), []byte{field})")
	function(ix, "nodeSlot").exact(
		"return K(sp.slotTag, []byte{keyNode}, []byte{byte(level)}, index5(i))")
	function(ix, "nodeKey").exact(
		"if i < uint64(len(s.sp.firstNodes[0])) && uint(level) <= MarkerSetDepth { return s.sp.firstNodes[level][i] }",
		"return s.sp.nodeSlot(level, i)")
	function(ix, "indexRootKey").exact(
		"return s.sp.rootSlot")
	function(ix, "indexNodeKey").exact(
		"if id < uint64(len(s.sp.firstBranches)) && field < byte(len(s.sp.firstBranches[0])) { return s.sp.firstBranches[id][field] }",
		"return s.sp.branchSlot(id, field)")
	function(ix, "branchSlot").exact(
		"return K(sp.slotTag, []byte{keyIndexNode}, index5(id), []byte{field})")
	function(ix, "setLeaf").exact(
		"s.set(s.leafKey(pos, leafValue), l.key)",
		"s.set(s.leafKey(pos, leafNextValue), l.nextKey)",
		"s.set(s.leafKey(pos, leafNextIndex), word(l.nextIndex))",
		"if s.sp.layout == layoutCoinMarker { s.set(s.leafKey(pos, leafExtra), word(l.extra)) }")
	function(ix, "get").exact(
		"if v, ok := s.writes[key]; ok { return v }",
		"return s.st.GetState(s.sp.account(), key)")
	function(ix, "set").exact(
		"if s.writes == nil { const slots = 2*MarkerSetDepth + 1 + 4 + 2 + 1 + 4 s.writes = make(map[common.Hash]common.Hash, slots) s.order = make([]common.Hash, 0, slots) }",
		"if _, ok := s.writes[key]; !ok { s.order = append(s.order, key) }",
		"s.writes[key] = value")
	function(ix, "node").exact(
		"if h := s.get(s.nodeKey(level, i)); h != (common.Hash{}) { return h }",
		"return s.sp.defaultNode(level, i)")
	function(ix, "pathParent").exact(
		"sib := s.node(level, pos^1)",
		"if pos&1 == 1 { return s.sp.hashNode(level, sib, cur) }",
		"return s.sp.hashNode(level, cur, sib)")
	function(ix, "updatePaths").exact(
		"join := bits.Len64(lowPos ^ at)",
		"var branch [MarkerSetDepth]common.Hash",
		"lower, cur := s.sp.hashLeaf(low), s.sp.hashLeaf(added)",
		"for level := 0; level < join; level++ { pos := lowPos >> level s.set(s.nodeKey(level, pos), lower) branch[level] = cur if level+1 < join { lower = s.pathParent(level, pos, lower) } cur = s.pathParent(level, at>>level, cur) }",
		"for level := join; level < MarkerSetDepth; level++ { pos := at >> level s.set(s.nodeKey(level, pos), cur) cur = s.pathParent(level, pos, cur) }",
		"s.set(s.nodeKey(MarkerSetDepth, 0), cur)",
		"for level := 0; level < join; level++ { s.set(s.nodeKey(level, at>>level), branch[level]) }")
	function(ix, "plan").exact(
		"limit, err := s.limit()",
		"if err != nil { return err }",
		"if s.sp.sequential { at = limit }",
		"lowPos, apply, err := s.lowLeaf(key, limit, at)",
		"if err != nil { return err }",
		`if lowPos >= markerSetCapacity || at >= markerSetCapacity { return s.corrupt("path positions %d and %d exceed the indexed tree", lowPos, at) }`,
		"low, err := s.leaf(lowPos)",
		"if err != nil { return err }",
		`if bytes.Compare(low.key[:], key[:]) >= 0 || (low.nextKey != (common.Hash{}) && bytes.Compare(key[:], low.nextKey[:]) >= 0) { return s.corrupt("low leaf %d does not hold %x", lowPos, key) }`,
		"added := setLeaf{key: key, nextKey: low.nextKey, nextIndex: low.nextIndex, extra: extra}",
		"low.nextKey, low.nextIndex = key, at",
		"s.setLeaf(at, added)",
		"s.set(s.leafKey(lowPos, leafNextValue), low.nextKey)",
		"s.set(s.leafKey(lowPos, leafNextIndex), word(low.nextIndex))",
		"if s.sp.sequential { s.set(s.countKey(), word(at+1)) }",
		"s.updatePaths(lowPos, low, at, added)",
		"apply()",
		"return nil")
	function(ix, "commit").exact(
		"if len(s.order) == 0 { return }",
		"addr := s.sp.account()",
		"ensureAccount(s.st, addr)",
		"for _, key := range s.order { s.st.SetState(addr, key, s.writes[key]) }")
}

func projectLedger(b *strings.Builder, dir string, p, c, t, m, l, types *ast.File) {
	checkLeaf(p, c, t, m, l)
	checkTotals(p, c)
	ix := read(dir, "core/ghosttree/indexedset.go", "ef721ea46ed4b249c2b59f8f2fb54c4436db50bb9e89787eea2baad6b9fa632a")
	checkIndex(m, ix)
	depth := read(dir, "core/ghosttree/depth_32.go", "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5")
	list := func(k string, x []byte) {
		v := make([]string, len(x))
		for i, n := range x {
			v[i] = strconv.Itoa(int(n))
		}
		fmt.Fprintf(b, "def %s : List Nat := [%s]\n", k, strings.Join(v, ", "))
	}
	tag := func(k string, f *ast.File, name string) {
		s, err := strconv.Unquote(text(declaration(f, name)))
		if err != nil || len(s) > 255 {
			panic("unexpected tag " + name)
		}
		list(k, append([]byte{byte(len(s))}, s...))
	}
	typ := func(k, name string) {
		seq := declaration(p, name).(*ast.CompositeLit)
		expect(text(seq.Type), "[2]byte")
		if len(seq.Elts) != 2 {
			panic("unexpected type")
		}
		list(k, []byte{byte(number(text(seq.Elts[0]))), byte(number(text(seq.Elts[1])))})
	}
	expect(text(declaration(t, "EmptyLeaf")), "K(TagEmptyLeaf)")
	tag("nodeEmpty", t, "TagEmptyLeaf")
	tag("nodeInterval", m, "TagMarkerSetLeaf")
	tag("nodeIntervalTree", m, "TagMarkerSetNode")
	tag("coinInterval", m, "TagCoinMarkerSetLeaf")
	tag("coinIntervalTree", m, "TagCoinMarkerSetNode")
	fmt.Fprintf(b, "def setDepth : Nat := %d\ndef indexBytes : Nat := %d\n", value(ix, "MarkerSetDepth"), value(ix, "markerIndexSize"))
	projectDeposit(b, dir, p, c, l)
	tag("coinDepositTag", p, "TagCommitReceipt")
	tag("dataDepositTag", p, "TagDataCommitReceipt")
	tag("nodeCoinTag", p, "TagCommitment")
	tag("nodeDataTag", p, "TagDataCommitment")
	tag("nodeCoinTree", t, "TagCoinNode")
	tag("nodeDataTree", t, "TagDataNode")
	typ("nodeCoinKind", "CoinV2")
	typ("nodeDataKind", "DataV2")
	fmt.Fprintf(b, "def nodeDepth : Nat := %d\n", value(depth, "releaseDepth"))
	fmt.Fprintf(b, "def commitVersion : Nat := %d\n", value(p, "SaltedCommitVersion"))
	fmt.Fprintf(b, "def slotIn : Nat := %d\ndef slotOut : Nat := %d\n", value(p, "SlotTotalIn"), value(p, "SlotTotalOut"))
	expect(text(declaration(p, "GasPriv")), "types.GhostRevealGas")
	expect(text(declaration(p, "GasData")), "types.GhostDataRevealGas")
	fmt.Fprintf(b, "def feeSteps : Nat := %d\n", value(p, "FeeSteps"))
	fmt.Fprintf(b, "def gasCoin : Nat := %d\ndef gasData : Nat := %d\n", value(types, "GhostRevealGas"), value(types, "GhostDataRevealGas"))
	for _, name := range []string{"MaxGlobalPosition", "NoGlobalPosition"} {
		v := capture(declaration(l, name), `uint64\((0x[0-9a-f]+)\)`)
		fmt.Fprintf(b, "def node%s : Nat := %d\n", name, number(v))
	}
	b.WriteString(`
structure Cell where
  key : Nat
  next : Nat
  nextIndex : Nat
  extra : Nat

abbrev Index := Nat → Option Cell

def insertCell (ix : Index) (low at' key extra : Nat) (old : Cell) : Index :=
  fun i =>
    if i = at' then some ⟨key, old.next, old.nextIndex, extra⟩
    else if i = low then some { old with next := key, nextIndex := at' }
    else ix i

`)
}
