// Collect the actual order and failure continuations of the ordinary entry
// points. All sources are parsed as data. The projections assume normal
// returns, valid snapshots and successful, coherent state access.
package main

import (
	"fmt"
	"go/ast"
	"os"
	"strings"
)

func checkJournal(dir string) {
	db := read(dir, "core/state/statedb.go", "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8")
	obj := read(dir, "core/state/state_object.go", "14dced452c9bbcdea8172acba4381a33b72c2be219d431c7dac51fd2e2b266e5")
	j := read(dir, "core/state/journal.go", "43efab8be85f1e21f1325a81041a6fa0ee171576a2a7259ec546753fa845822a")
	method(db, "*StateDB", "Snapshot").exact(
		"id := s.nextRevisionId", "s.nextRevisionId++",
		"s.validRevisions = append(s.validRevisions, revision{id, s.journal.length()})",
		"return id")
	method(db, "*StateDB", "RevertToSnapshot").exact(
		"idx := sort.Search(len(s.validRevisions), func(i int) bool { return s.validRevisions[i].id >= revid })",
		`if idx == len(s.validRevisions) || s.validRevisions[idx].id != revid { panic(fmt.Errorf("revision id %v cannot be reverted", revid)) }`,
		"snapshot := s.validRevisions[idx].journalIndex",
		"s.journal.revert(s, snapshot)", "s.validRevisions = s.validRevisions[:idx]")
	method(j, "*journal", "length").exact("return len(j.entries)")
	method(j, "*journal", "revert").exact(
		"for i := len(j.entries) - 1; i >= snapshot; i-- { j.entries[i].revert(statedb) if addr := j.entries[i].dirtied(); addr != nil { if j.dirties[*addr]--; j.dirties[*addr] == 0 { delete(j.dirties, *addr) } } }",
		"j.entries = j.entries[:snapshot]")
	method(db, "*StateDB", "AddLog").exact("s.journal.append(addLogChange{txhash: s.thash})",
		"log.TxHash = s.thash", "log.TxIndex = uint(s.txIndex)", "log.Index = s.logSize",
		"s.logs[s.thash] = append(s.logs[s.thash], log)", "s.logSize++")
	method(j, "addLogChange", "revert").exact("logs := s.logs[ch.txhash]",
		"if len(logs) == 1 { delete(s.logs, ch.txhash) } else { s.logs[ch.txhash] = logs[:len(logs)-1] }",
		"s.logSize--")
	method(obj, "*stateObject", "SetState").exact("prev := s.GetState(key)", "if prev == value { return }",
		"s.db.journal.append(storageChange{account: &s.address, key: key, prevalue: prev})",
		"s.setState(key, value)")
	method(obj, "*stateObject", "setState").exact("s.dirtyStorage[key] = value")
	method(j, "storageChange", "revert").exact("s.getStateObject(*ch.account).setState(ch.key, ch.prevalue)")
	method(db, "*StateDB", "GetBalance").exact("stateObject := s.getStateObject(addr)",
		"if stateObject != nil { return stateObject.Balance() }", "return common.U2560")
	for _, op := range []string{"AddBalance", "SubBalance"} {
		method(db, "*StateDB", op).exact("stateObject := s.getOrNewStateObject(addr)",
			"if stateObject != nil { stateObject."+op+"(amount) }")
	}
	method(obj, "*stateObject", "Balance").exact("return s.data.Balance")
	method(obj, "*stateObject", "AddBalance").exact(
		"if amount.IsZero() { if s.empty() { s.touch() } return }",
		"s.SetBalance(new(uint256.Int).Add(s.Balance(), amount))")
	method(obj, "*stateObject", "SubBalance").exact(
		"if amount.IsZero() { return }",
		"s.SetBalance(new(uint256.Int).Sub(s.Balance(), amount))")
	method(obj, "*stateObject", "SetBalance").exact(
		"s.db.journal.append(balanceChange{account: &s.address, prev: new(uint256.Int).Set(s.data.Balance)})",
		"s.setBalance(amount)")
	method(obj, "*stateObject", "setBalance").exact("s.data.Balance = amount")
	method(j, "balanceChange", "revert").exact("s.getStateObject(*ch.account).setBalance(ch.prev)")
	method(obj, "*stateObject", "SetNonce").exact(
		"s.db.journal.append(nonceChange{account: &s.address, prev: s.data.Nonce})",
		"s.setNonce(nonce)")
	method(obj, "*stateObject", "setNonce").exact("s.data.Nonce = nonce")
	method(j, "nonceChange", "revert").exact("s.getStateObject(*ch.account).setNonce(ch.prev)")
	create := method(db, "*StateDB", "createObject")
	guard := create[2].(*ast.IfStmt)
	expect(text(guard.Cond), "prev == nil")
	body(guard.Body.List).exact("s.journal.append(createObjectChange{account: &addr})")
	method(j, "createObjectChange", "revert").exact(
		"delete(s.stateObjects, *ch.account)", "delete(s.stateObjectsDirty, *ch.account)")
}

// Classify the exits of the guard belonging to the operation itself.
func recovery(s ast.Stmt, helper bool) string {
	g := s.(*ast.IfStmt)
	expect(text(g.Cond), "err != nil")
	if g.Else != nil {
		panic("unexpected recovery branch")
	}
	stmts := g.Body.List
	ret, ok := stmts[len(stmts)-1].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 || text(ret.Results[0]) == "nil" {
		panic("expected error exit")
	}
	if len(stmts) == 2 {
		expect(text(stmts[0]), "st.RevertToSnapshot(snap)")
		return "restore"
	}
	if len(stmts) != 1 {
		panic("unexpected error continuation")
	}
	if call, ok := ret.Results[0].(*ast.CallExpr); ok && text(call.Fun) == "fail" {
		if !helper {
			panic("rollback helper is absent")
		}
		return "restore"
	}
	return "direct"
}

func phases(b body, helper bool) []string {
	expect(text(b[0]), "snap := st.Snapshot()")
	b = b[1:]
	if helper {
		expect(text(b[0]), "fail := func(err error) error { st.RevertToSnapshot(snap) return err }")
		b = b[1:]
	}
	var out []string
	add := func(name, action string) { out = append(out, "(."+name+", ."+action+")") }
	expect(text(b[len(b)-1]), "return nil")
	for i := 0; i < len(b)-1; i++ {
		s := b[i]
		if a, ok := s.(*ast.AssignStmt); ok {
			if text(a.Lhs[0]) == "data" {
				continue
			}
			expect(text(a.Lhs[1]), "err")
			name := map[string]string{
				"ghosttree.AppendTagged":     "appendLeaf",
				"receiptLocation":            "location",
				"ghosttree.GlobalPositionOf": "position",
			}[text(a.Rhs[0].(*ast.CallExpr).Fun)]
			if name == "" {
				panic("unexpected fallible stage")
			}
			i++
			add(name, recovery(b[i], helper))
			continue
		}
		if g, ok := s.(*ast.IfStmt); ok {
			if text(g.Cond) == "c.Salt != nil" {
				body(g.Body.List).exact("data = append(data, c.Salt[:]...)")
				continue
			}
			call := g.Init.(*ast.AssignStmt).Rhs[0].(*ast.CallExpr)
			switch text(call.Fun) {
			case "ghosttree.MarkSpent":
				add("mark", recovery(g, helper))
			case "addTotal":
				name := map[string]string{"SlotTotalIn": "creditTotal", "SlotTotalOut": "debitTotal"}[text(call.Args[1])]
				if name == "" {
					panic("unknown accounting slot")
				}
				add(name, recovery(g, helper))
			default:
				panic("unexpected guard")
			}
			continue
		}
		switch text(s) {
		case "st.SubBalance(from, DataReserve)":
			add("debitSender", "infallible")
		case "st.AddBalance(r.Recipient, r.Out)":
			add("payRecipient", "infallible")
		case "st.AddBalance(env.Header.Coinbase, fee.Tip)":
			add("tipMiner", "infallible")
		default:
			expect(text(s.(*ast.ExprStmt).X.(*ast.CallExpr).Fun), "st.AddLog")
			add("receipt", "infallible")
		}
	}
	return out
}

// The append returns directly on an error. Those returns precede
// publication. The fallible plan stages are assumed to be read-only.
func checkPublication(t, p, r *ast.File) {
	function(t, "AppendTagged").exact(
		"if err := Release.Check(); err != nil { return AppendResult{}, err }",
		"if !kind.valid() { return AppendResult{}, ErrUnknownKind }",
		"if leaf == (common.Hash{}) { return AppendResult{}, ErrZeroLeaf }",
		"if height == math.MaxUint64 { return AppendResult{}, ErrBlockHeight }",
		"g, err := nextGlobal(Release, st, kind, height)",
		"if err != nil { return AppendResult{}, err }", "var lookup *iset",
		"if !tag.IsZero() { if lookup, err = planLookup(st, kind, g, tag); err != nil { return AppendResult{}, err } }",
		"res, err := appendLeaf(Release, st, kind, height, leaf)",
		"if err != nil { return AppendResult{}, err }",
		"noteBlockStart(st, leafList(kind), height, g)", "if lookup != nil { lookup.commit() }",
		"return res, nil")
	function(t, "appendLeaf")[12:].exact("store(p, st, kind, old, &s)",
		"return AppendResult{Kind: kind, TreeIndex: s.index, Position: uint32(position), Leaf: leaf}, nil")
	function(p, "addTotal").exact(
		"key := ghosttree.Slot(slot)", "cur := new(uint256.Int).SetBytes32(st.GetState(ghost.PrivTotalsAccount, key).Bytes())",
		"sum, overflow := new(uint256.Int).AddOverflow(cur, v)",
		`if overflow { return fmt.Errorf("%w: slot %d overflows", ErrTotals, slot) }`,
		"if !st.Exist(ghost.PrivTotalsAccount) { st.CreateAccount(ghost.PrivTotalsAccount) }",
		"if st.GetNonce(ghost.PrivTotalsAccount) == 0 { st.SetNonce(ghost.PrivTotalsAccount, 1) }",
		"st.SetState(ghost.PrivTotalsAccount, key, common.Hash(sum.Bytes32()))", "return nil")
	function(r, "ApplyDataReveal")[:2].exact(
		"r, purpose, fee, err := checkDataReveal(st, env, verifier, envelope, transferDecodedProof)",
		"if err != nil { return err }")
}

func checkBlock(dir string) {
	processor := read(dir, "core/state_processor.go", "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34")
	apply := function(processor, "applyGhostReveal")
	cases := apply[4].(*ast.SwitchStmt)
	expect(text(cases.Tag), "tx.Type()")
	expect(text(cases.Body.List[0]), "case types.GhostRevealTxType: err = ghostpriv.ApplyReveal(statedb, env, ghostpriv.ActiveVerifier(), tx.GhostRevealEnvelope())")
	expect(text(cases.Body.List[1]), "case types.GhostDataRevealTxType: err = ghostpriv.ApplyDataReveal(statedb, env, ghostpriv.ActiveVerifier(), tx.GhostDataRevealEnvelope())")
	apply[5:].exact("if err != nil { return nil, err }",
		"return ghostNativeReceipt(config, statedb, header, blockHash, tx, gas, usedGas), nil")
	receipt := function(processor, "ghostNativeReceipt")
	expect(text(receipt[4].(*ast.AssignStmt).Rhs[0].(*ast.UnaryExpr).X.(*ast.CompositeLit).Elts[2]),
		"Status: types.ReceiptStatusSuccessful")
	receipt.contains("receipt.Logs = statedb.GetLogs(tx.Hash(), header.Number.Uint64(), blockHash)",
		"receipt.TransactionIndex = uint(statedb.TxIndex())", "return receipt")
}

func checkAuxiliary(dir string, t, m *ast.File) {
	d := read(dir, "core/ghosttree/lookupdigest.go", "0a8102abb94dfcb5ff998f809f87487141e9fe57022290f05395bcad4a2d99c6")
	function(d, "listAccount").exact(
		"switch list { case listCoinLeaves: return ghost.CoinTreeAccount case listDataLeaves: return ghost.DataTreeAccount case listCoinMarkers: return ghost.CoinMarkerAccount }",
		"return ghost.DataMarkerAccount")
	if text(declaration(d, "recordKeys")) != "buildRecordKeys()" {
		panic("lookup slot table")
	}
	function(d, "buildRecordKeys").exact(
		"for list := range keys { for field := range keys[list] { keys[list][field] = K(TagBlockLookupSlot, []byte{byte(list), byte(field)}) } }",
		"return keys")
	function(d, "recordKey").exact("return recordKeys[list][field]")
	function(d, "blockStart").exact(
		`addr := listAccount(list)`,
		`h, ok := readUint(st.GetState(addr, recordKey(list, recordHeight)))`,
		`if !ok { return 0, false, fmt.Errorf("%w: block record %d height out of range", ErrCorruptTreeState, list) }`,
		`if h == 0 || h-1 != height { return 0, false, nil }`,
		`start, ok := readUint(st.GetState(addr, recordKey(list, recordStart)))`,
		`if !ok { return 0, false, fmt.Errorf("%w: block record %d start out of range", ErrCorruptTreeState, list) }`,
		`return start, true, nil`)
	function(d, "noteBlockStart").exact("addr := listAccount(list)",
		"if st.GetState(addr, recordKey(list, recordHeight)) == word(height+1) { return }",
		"ensureAccount(st, addr)",
		"st.SetState(addr, recordKey(list, recordHeight), word(height+1))",
		"st.SetState(addr, recordKey(list, recordStart), word(start))")
	function(t, "ensureAccount").exact(
		"if !st.Exist(addr) { st.CreateAccount(addr) }",
		"if st.GetNonce(addr) == 0 { st.SetNonce(addr, 1) }")
	function(t, "TreeAccount").exact("if kind == Data { return ghost.DataTreeAccount }", "return ghost.CoinTreeAccount")
	l := read(dir, "core/ghosttree/lookup.go", "aabeee3101f4a43bd398147395cc05bc9d8fca862e240340ebac99dbbff64fcd")
	for _, kind := range []string{"coin", "data"} {
		name := strings.ToUpper(kind[:1]) + kind[1:]
		for _, item := range []struct {
			file          *ast.File
			spec, account string
		}{
			{m, "MarkerSpec", "MarkerAccount"}, {l, "LookupSpec", "TreeAccount"},
		} {
			spec := declaration(item.file, kind+item.spec).(*ast.CallExpr)
			expect(text(spec.Args[0].(*ast.CompositeLit).Elts[1]), "account: func() common.Address { return ghost."+name+item.account+" }")
		}
	}
}

func projectJournal(dir string, r, t, a, m *ast.File, dest string) {
	checkJournal(dir)
	checkBlock(dir)
	checkAuxiliary(dir, t, m)
	c := read(dir, "core/ghostpriv/commit.go", "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958")
	p := read(dir, "core/ghostpriv/ghostpriv.go", "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf")
	private := read(dir, "params/ghost/privaccounts.go", "cb2ebd85515b943d94d279374967e9681bd7201eb6fc810dc60e2bbf5132f9f7")
	checkReceipt(dir, p)
	checkPublication(t, p, r)
	var b strings.Builder
	b.WriteString(`import MarkerStep

/- Phases in snapshot order and the source continuation on an error.
   Header, proof and balance checks precede these programs. -/
namespace Ghost.Journal

inductive Phase where
  | appendLeaf | location | position | mark | creditTotal | debitTotal
  | debitSender | payRecipient | tipMiner | receipt
  deriving DecidableEq

inductive Recovery where
  | direct
  | restore
  | infallible
  deriving DecidableEq

abbrev Program := List (Phase × Recovery)
`)
	emit := func(name string, steps []string) {
		fmt.Fprintf(&b, "\ndef %s : Program :=\n  [%s]\n", name, strings.Join(steps, ",\n   "))
	}
	coin := phases(function(c, "appendCommit")[1:], false)
	// The deposit is debited by the outer caller on success only.
	function(c, "ApplyCommit")[2:].exact("if err := appendCommit(st, height, c); err != nil { return err }", "st.SubBalance(from, c.Value)", "return nil")
	emit("coinDeposit", append(coin, "(.debitSender, .infallible)"))
	emit("dataDeposit", phases(function(c, "ApplyDataCommit")[3:], false))
	emit("coinSpend", phases(function(r, "applyCheckedReveal")[1:], true))
	emit("dataSpend", phases(function(r, "ApplyDataReveal")[2:], false))
	fmt.Fprintf(&b, "\ndef coinTree : Spend.Address := %s\n", address(a, "CoinTreeAccount"))
	fmt.Fprintf(&b, "def dataTree : Spend.Address := %s\n", address(a, "DataTreeAccount"))
	fmt.Fprintf(&b, "def totals : Spend.Address := %s\n", address(private, "PrivTotalsAccount"))
	b.WriteString("\nend Ghost.Journal\n")
	if err := os.WriteFile(dest, []byte(b.String()), 0600); err != nil {
		panic(err)
	}
}

// Check the status, type and three log fields actually committed by the
// receipt trie. Metadata filled by the database is outside the encoding.
func encodedFields(file *ast.File, name string, fields ...string) {
	var actual []string
	ast.Inspect(file, func(n ast.Node) bool {
		spec, ok := n.(*ast.TypeSpec)
		if ok && spec.Name.Name == name {
			for _, f := range spec.Type.(*ast.StructType).Fields.List {
				if f.Tag != nil && strings.Contains(f.Tag.Value, `rlp:"-"`) {
					continue
				}
				actual = append(actual, f.Names[0].Name+" "+text(f.Type))
			}
			return false
		}
		return true
	})
	expect(strings.Join(actual, ", "), strings.Join(fields, ", "))
}

func checkReceipt(dir string, p *ast.File) {
	r := read(dir, "core/types/receipt.go", "62e98f2ac5bef9a2a53413b404585d75bc5a9a1e9fa9b7a1877c36efdf0dcda1")
	l := read(dir, "core/types/log.go", "66814e96d565f73b4dd5b59b13b3e73a38a7f944833f0d2ccbd2efcc2fcb4105")
	index := read(dir, "core/types/hashing.go", "c5a68b2b213c50a3b9934420f30f963dde8c04a9c88b342097dda0fe50b485db")
	encodedFields(r, "receiptRLP", "PostStateOrStatus []byte", "CumulativeGasUsed uint64", "Bloom Bloom", "Logs []*Log")
	encodedFields(l, "Log", "Address common.Address", "Topics []common.Hash", "Data []byte")
	expect(text(declaration(p, "TagRevealReceipt")), `"ghost/reveal-receipt/v1"`)
	expect(text(declaration(p, "TagDataRevealReceipt")), `"ghost/data-reveal-receipt/v1"`)
	expect(text(declaration(r, "receiptStatusSuccessfulRLP")), "[]byte{0x01}")
	method(r, "*Receipt", "statusEncoding").exact(
		"if len(r.PostState) == 0 { if r.Status == ReceiptStatusFailed { return receiptStatusFailedRLP } return receiptStatusSuccessfulRLP }",
		"return r.PostState")
	method(r, "Receipts", "EncodeIndex").exact(
		"r := rs[i]",
		"data := &receiptRLP{r.statusEncoding(), r.CumulativeGasUsed, r.Bloom, r.Logs}",
		"if r.Type == LegacyTxType { rlp.Encode(w, data) return }",
		"w.WriteByte(r.Type)",
		"switch r.Type { case AccessListTxType, DynamicFeeTxType, BlobTxType, GhostRevealTxType, GhostDataRevealTxType, GhostAccountTxType, GhostPolicyRevealTxType, GhostPolicyActionTxType, GhostBundleTxType, GhostPublicRootTxType, GhostBindingTxType, GhostDirectRevealTxType: rlp.Encode(w, data) default: }")
	function(index, "encodeForDerive").exact("buf.Reset()", "list.EncodeIndex(i, buf)", "return common.CopyBytes(buf.Bytes())")
	function(index, "DeriveSha").contains(
		"if list.Len() > 0 { indexBuf = rlp.AppendUint64(indexBuf[:0], 0) value := encodeForDerive(list, 0, valueBuf) hasher.Update(indexBuf, value) }",
		"return hasher.Hash()")
}
