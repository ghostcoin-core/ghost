// Extract path history offsets, branch guards and byte widths from the pinned
// Go AST. Require the surrounding calls and data movement in execution order.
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
	"strconv"
	"strings"
	"text/template"
)

var files = token.NewFileSet()
var methods = map[string]*ast.BlockStmt{}
var terms = map[string]string{}

func require(ok bool, name string) {
	if !ok {
		panic("path projection: " + name)
	}
}

func text(node ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, files, node); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func decimal(x ast.Expr) string {
	n, err := strconv.ParseUint(text(x), 0, 32)
	if err != nil {
		panic(err)
	}
	return strconv.FormatUint(n, 10)
}

func read(path string) {
	f, err := parser.ParseFile(files, filepath.Join(os.Args[1], path), nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			key := d.Name.Name
			if d.Recv != nil {
				key = strings.TrimPrefix(text(d.Recv.List[0].Type), "*") + "." + key
			}
			methods[key] = d.Body
		case *ast.GenDecl:
			if d.Tok != token.CONST {
				continue
			}
			for _, spec := range d.Specs {
				v := spec.(*ast.ValueSpec)
				key := v.Names[0].Name
				switch key {
				case "HashLength", "AddressLength", "accountIndexSize", "slotIndexSize", "historyMetaSize", "stateHistoryVersion":
					terms[key] = strconv.Itoa(constant(v.Values[0]))
				}
			}
		}
	}
}

func body(name string) *ast.BlockStmt {
	b := methods[name]
	require(b != nil, name)
	return b
}

func exact(name, want string) {
	require(text(body(name)) == strings.Join(strings.Fields("{ "+want+" }"), " "), name)
}

func ordered(name string, parts ...string) {
	rest := text(body(name))
	for _, part := range parts {
		_, tail, ok := strings.Cut(rest, part)
		require(ok, name+" missing "+part)
		rest = tail
	}
}

func branch(name, first string) *ast.IfStmt {
	var found *ast.IfStmt
	ast.Inspect(body(name), func(n ast.Node) bool {
		x, ok := n.(*ast.IfStmt)
		if ok && strings.HasPrefix(text(x.Body), "{ "+first) {
			require(found == nil, name+" duplicate "+first)
			found = x
		}
		return true
	})
	require(found != nil, name+" if "+first)
	return found
}

// Only the operands and operator classes admitted by this projection are
// supported. A changed polarity generates a changed Lean expression.
func binary(name string, x ast.Expr, left, right string) token.Token {
	if p, ok := x.(*ast.ParenExpr); ok {
		x = p.X
	}
	b, ok := x.(*ast.BinaryExpr)
	require(ok && text(b.X) == left && text(b.Y) == right, name)
	return b.Op
}

func compare(name string, x ast.Expr, left, right string) string {
	switch binary(name, x, left, right) {
	case token.EQL:
		return "="
	case token.NEQ:
		return "≠"
	}
	panic("unexpected equality in " + name)
}

func constant(x ast.Expr) int {
	switch v := x.(type) {
	case *ast.BasicLit:
		n, err := strconv.Atoi(decimal(v))
		if err != nil {
			panic(err)
		}
		return n
	case *ast.SelectorExpr:
		require(text(v.X) == "common", "width")
		n, err := strconv.Atoi(terms[v.Sel.Name])
		if err != nil {
			panic(err)
		}
		return n
	case *ast.BinaryExpr:
		a, b := constant(v.X), constant(v.Y)
		switch v.Op {
		case token.ADD:
			return a + b
		case token.MUL:
			return a * b
		}
	case *ast.CallExpr:
		require(text(v.Fun) == "uint8" && len(v.Args) == 1, "history version")
		return constant(v.Args[0])
	}
	panic("unknown width " + text(x))
}

func emptyTest(name string, x ast.Expr, field, lean string) string {
	if compare(name, x, "len("+field+")", "0") == "=" {
		return lean + ".isEmpty"
	}
	return "!" + lean + ".isEmpty"
}

func sortTest(name string, x ast.Expr, cmp string) string {
	switch binary(name, x, cmp, "0") {
	case token.GEQ:
		return "≥"
	case token.GTR:
		return ">"
	}
	panic("unexpected order test in " + name)
}

func projectWire() {
	ordered("accountIndex.encode", "var buf [accountIndexSize]byte", "copy(buf[:], i.address.Bytes())",
		"buf[common.AddressLength] = i.length", "binary.BigEndian.PutUint32(buf[common.AddressLength+1:], i.offset)",
		"binary.BigEndian.PutUint32(buf[common.AddressLength+5:], i.storageOffset)",
		"binary.BigEndian.PutUint32(buf[common.AddressLength+9:], i.storageSlots)", "return buf[:]")
	ordered("accountIndex.decode", "i.address = common.BytesToAddress(blob[:common.AddressLength])",
		"i.length = blob[common.AddressLength]", "i.offset = binary.BigEndian.Uint32(blob[common.AddressLength+1:])",
		"i.storageOffset = binary.BigEndian.Uint32(blob[common.AddressLength+5:])",
		"i.storageSlots = binary.BigEndian.Uint32(blob[common.AddressLength+9:])")
	ordered("slotIndex.encode", "var buf [slotIndexSize]byte", "copy(buf[:common.HashLength], i.hash.Bytes())",
		"buf[common.HashLength] = i.length", "binary.BigEndian.PutUint32(buf[common.HashLength+1:], i.offset)", "return buf[:]")
	ordered("slotIndex.decode", "i.hash = common.BytesToHash(blob[:common.HashLength])",
		"i.length = blob[common.HashLength]", "i.offset = binary.BigEndian.Uint32(blob[common.HashLength+1:])")
	ordered("meta.encode", "historyMetaSize+len(m.incomplete)*common.AddressLength", "buf[0] = m.version",
		"copy(buf[1:1+common.HashLength], m.parent.Bytes())", "copy(buf[1+common.HashLength:1+2*common.HashLength], m.root.Bytes())",
		"binary.BigEndian.PutUint64(buf[1+2*common.HashLength:historyMetaSize], m.block)",
		"for i, h := range m.incomplete { copy(buf[i*common.AddressLength+historyMetaSize:], h.Bytes()) }")
	ordered("meta.decode", "if len(blob) < 1", "switch blob[0]", "case stateHistoryVersion:",
		"if len(blob) < historyMetaSize", "if (len(blob)-historyMetaSize)%common.AddressLength != 0",
		"m.version = blob[0]", "m.parent = common.BytesToHash(blob[1 : 1+common.HashLength])",
		"m.root = common.BytesToHash(blob[1+common.HashLength : 1+2*common.HashLength])",
		"m.block = binary.BigEndian.Uint64(blob[1+2*common.HashLength : historyMetaSize])",
		"for pos := historyMetaSize; pos < len(blob);", "common.BytesToAddress(blob[pos:pos+common.AddressLength])",
		"pos += common.AddressLength", "default: return")
	ordered("decoder.verify", "len(r.accountIndexes)%accountIndexSize != 0 || len(r.accountIndexes) == 0",
		"len(r.storageIndexes)%slotIndexSize != 0", "return nil")
}

func projectLayout() {
	ordered("newHistory", "for addr := range states.Accounts", "slices.SortFunc(accountList, common.Address.Cmp)",
		"for addr, slots := range states.Storages", "for slotHash := range slots", "slices.SortFunc(slist, common.Hash.Cmp)",
		"storageList[addr] = slist", "for addr := range states.Incomplete", "slices.SortFunc(incomplete, common.Address.Cmp)",
		"version: stateHistoryVersion,", "parent: parent,", "root: root,", "block: block,", "incomplete: incomplete,",
		"accounts: states.Accounts,", "accountList: accountList,", "storages: states.Storages,", "storageList: storageList,")
	ordered("history.encode", "for _, addr := range h.accountList", "address: addr,",
		"length: uint8(len(h.accounts[addr])),", "offset: uint32(len(accountData)),", "slots, exist := h.storages[addr]",
		"if exist { for _, slotHash := range h.storageList[addr]", "hash: slotHash,",
		"length: uint8(len(slots[slotHash])),", "offset: uint32(len(storageData)),",
		"storageData = append(storageData, slots[slotHash]...)", "storageIndexes = append(storageIndexes, sIndex.encode()...)",
		"accIndex.storageOffset = slotNumber", "accIndex.storageSlots = uint32(len(slots))",
		"slotNumber += uint32(len(slots))", "accountData = append(accountData, h.accounts[addr]...)",
		"accountIndexes = append(accountIndexes, accIndex.encode()...)",
		"return accountData, storageData, accountIndexes, storageIndexes")
	const a = "decoder.readAccount"
	terms["AccountOrder"] = sortTest(a, branch(a, "return accountIndex{}, nil, errors.New(\"account is not in order\")").Cond,
		"bytes.Compare(r.lastAccount.Bytes(), index.address.Bytes())")
	terms["AccountGap"] = compare(a, branch(a, "return accountIndex{}, nil, errors.New(\"account data buffer is gaped\")").Cond,
		"index.offset", "r.lastAccountRead")
	ordered(a, "if (pos+1)*accountIndexSize > len(r.accountIndexes)", "index.decode(r.accountIndexes[pos*accountIndexSize : (pos+1)*accountIndexSize])",
		"if r.lastAccount != nil", "last := index.offset + uint32(index.length)", "if uint32(len(r.accountData)) < last",
		"data := r.accountData[index.offset:last]", "r.lastAccount = &index.address", "r.lastAccountRead = last")
	const s = "decoder.readStorage"
	terms["SlotOrder"] = sortTest(s, branch(s, "return nil, nil, errors.New(\"storage slot is not in order\")").Cond,
		"bytes.Compare(last.Bytes(), index.hash.Bytes())")
	terms["IndexGap"] = compare(s, branch(s, "return nil, nil, errors.New(\"storage index buffer is gapped\")").Cond,
		"start", "r.lastSlotIndexRead")
	terms["SlotGap"] = compare(s, branch(s, "return nil, nil, errors.New(\"storage data buffer is gapped\")").Cond,
		"index.offset", "r.lastSlotDataRead")
	ordered(s, "last common.Hash", "for j := 0; j < int(accIndex.storageSlots); j++",
		"start = (accIndex.storageOffset + uint32(j)) * uint32(slotIndexSize)",
		"end = (accIndex.storageOffset + uint32(j+1)) * uint32(slotIndexSize)",
		"if uint32(len(r.storageIndexes)) < end", "index.decode(r.storageIndexes[start:end])",
		"sEnd := index.offset + uint32(index.length)", "if uint32(len(r.storageData)) < sEnd",
		"storage[index.hash] = r.storageData[r.lastSlotDataRead:sEnd]", "list = append(list, index.hash)",
		"last = index.hash", "r.lastSlotIndexRead = end", "r.lastSlotDataRead = sEnd")
	ordered("history.decode", "r.verify()", "for i := 0; i < len(accountIndexes)/accountIndexSize; i++",
		"r.readAccount(i)", "accounts[accIndex.address] = accData", "r.readStorage(accIndex)",
		"if len(slotList) > 0", "storages[accIndex.address] = slotData", "h.accounts = accounts", "h.storages = storages")
	ordered("writeHistory", "newHistory(dl.rootHash(), dl.parentLayer().rootHash(), dl.block, dl.states)",
		"accountData, storageData, accountIndex, storageIndex := history.encode()",
		"rawdb.WriteStateHistory(freezer, dl.stateID(), history.meta.encode(), accountIndex, storageIndex, accountData, storageData)")
	ordered("readHistory", "rawdb.ReadStateHistoryMeta(freezer, id)", "m.decode(blob)",
		"rawdb.ReadStateAccountHistory(freezer, id)", "rawdb.ReadStateStorageHistory(freezer, id)",
		"rawdb.ReadStateAccountIndex(freezer, id)", "rawdb.ReadStateStorageIndex(freezer, id)",
		"dec.decode(accountData, storageData, accountIndexes, storageIndexes)")
	ordered("WriteStateHistory", "op.AppendRaw(stateHistoryMeta, id-1, meta)",
		"op.AppendRaw(stateHistoryAccountIndex, id-1, accountIndex)",
		"op.AppendRaw(stateHistoryStorageIndex, id-1, storageIndex)", "op.AppendRaw(stateHistoryAccountData, id-1, accounts)",
		"op.AppendRaw(stateHistoryStorageData, id-1, storages)")
	for call, table := range map[string]string{"ReadStateHistoryMeta": "Meta", "ReadStateAccountIndex": "AccountIndex",
		"ReadStateStorageIndex": "StorageIndex", "ReadStateAccountHistory": "AccountData", "ReadStateStorageHistory": "StorageData"} {
		ordered(call, "db.Ancient(stateHistory"+table+", id-1)")
	}
	ordered("ReadStateHistoryMetaList", "db.AncientRange(stateHistoryMeta, start-1, count, 0)")
}
func projectApply() {
	terms["RowEmpty"] = emptyTest("Apply", branch("Apply", "err = deleteAccount").Cond, "account", "e.old")
	terms["GlobalRoot"] = compare("Apply", branch("Apply", "return nil, fmt.Errorf(\"failed to revert state, want").Cond, "root", "prevRoot")
	ordered("Apply", "loader.OpenTrie(postRoot)", "for addr, account := range accounts",
		"deleteAccount(ctx, loader, addr)", "updateAccount(ctx, loader, addr)", "if err != nil",
		"root, result, err := tr.Commit(false)", "ctx.nodes.Merge(result)", "return ctx.nodes.Flatten(), nil")
	terms["SlotEmpty"] = emptyTest("updateAccount", branch("updateAccount", "err = st.Delete").Cond, "val", "s.old")
	terms["StorageRoot"] = compare("updateAccount", branch("updateAccount", "return errors.New(\"failed to reset storage trie\")").Cond,
		"root", "prev.Root")
	ordered("updateAccount", "addrHash := h.hash(addr.Bytes())", "types.FullAccount(ctx.accounts[addr])",
		"ctx.accountTrie.Get(addrHash.Bytes())", "post := types.NewEmptyStateAccount()",
		"if len(blob) != 0", "rlp.DecodeBytes(blob, &post)", "loader.OpenStorageTrie(ctx.postRoot, addrHash, post.Root)",
		"for key, val := range ctx.storages[addr]", "st.Delete(key.Bytes())", "st.Update(key.Bytes(), val)",
		"root, result, err := st.Commit(false)", "if result != nil", "ctx.nodes.Merge(result)",
		"rlp.EncodeToBytes(prev)", "return ctx.accountTrie.Update(addrHash.Bytes(), full)")
	terms["Unexpected"] = emptyTest("deleteAccount", branch("deleteAccount", "return errors.New(\"expect storage deletion\")").Cond,
		"val", "s.old")
	terms["ClearRoot"] = compare("deleteAccount", branch("deleteAccount", "return errors.New(\"failed to clear storage trie\")").Cond,
		"root", "types.EmptyRootHash")
	ordered("deleteAccount", "addrHash := h.hash(addr.Bytes())", "ctx.accountTrie.Get(addrHash.Bytes())",
		"if len(blob) == 0", "rlp.DecodeBytes(blob, &post)", "loader.OpenStorageTrie(ctx.postRoot, addrHash, post.Root)",
		"for key, val := range ctx.storages[addr]", "st.Delete(key.Bytes())", "root, result, err := st.Commit(false)",
		"if result != nil", "ctx.nodes.Merge(result)", "return ctx.accountTrie.Delete(addrHash.Bytes())")
	exact("MerkleLoader.OpenTrie", "return New(TrieID(root), l.db)")
	exact("MerkleLoader.OpenStorageTrie", "return New(StorageTrieID(stateRoot, addrHash, root), l.db)")
	ordered("FullAccount", "rlp.DecodeBytes(data, &slim)", "account.Nonce, account.Balance = slim.Nonce, slim.Balance",
		"if len(slim.Root) == 0", "account.Root = EmptyRootHash", "account.Root = common.BytesToHash(slim.Root)")
	const rev = "diskLayer.revert"
	terms["Current"] = compare(rev, branch(rev, "return nil, errUnexpectedHistory").Cond, "h.meta.root", "dl.rootHash()")
	terms["ZeroID"] = compare(rev, branch(rev, "return nil, fmt.Errorf(\"%w: zero state id").Cond, "dl.id", "0")
	ordered(rev, "if len(h.meta.incomplete) > 0", "triestate.Apply(h.meta.parent, h.meta.root, h.accounts, h.storages, loader)",
		"if err != nil { return nil, err }", "dl.stale = true", "if !dl.buffer.empty()",
		"dl.buffer.revert(dl.db.diskdb, nodes)", "writeNodes(batch, nodes, dl.cleans)",
		"rawdb.WritePersistentStateID(batch, dl.id-1)", "batch.Write()",
		"return newDiskLayer(h.meta.parent, dl.id-1, dl.db, dl.cleans, dl.buffer), nil")
}

func projectRecovery() {
	const check = "Database.Recoverable"
	terms["Parent"] = compare(check, branch(check, "return errors.New(\"unexpected state history\")").Cond, "m.parent", "parent")
	switch binary(check, body(check).List[4].(*ast.IfStmt).Cond, "*id", "dl.stateID()") {
	case token.GEQ:
		terms["Below"] = "<"
	case token.GTR:
		terms["Below"] = "≤"
	default:
		panic("unexpected state history ID guard")
	}
	ordered(check, "root = types.TrieRootHash(root)", "id := rawdb.ReadStateID(db.diskdb, root)",
		"if id == nil { return false }", "dl := db.tree.bottom()", "parent := root",
		"checkHistories(db.freezer, *id+1, dl.stateID()-*id,", "if len(m.incomplete) > 0", "parent = m.root", "== nil")
	const chunks = "checkHistories"
	set := branch(chunks, "number = ")
	cap := set.Body.List[0].(*ast.AssignStmt).Rhs[0]
	require(binary(chunks, set.Cond, "number", text(cap)) == token.GTR, chunks)
	terms["Chunk"] = decimal(cap)
	ordered(chunks, "for count > 0", "number := count", "rawdb.ReadStateHistoryMetaList(freezer, start, number)",
		"for _, blob := range blobs", "dec.decode(blob)", "check(&dec)", "count -= uint64(len(blobs))", "start += uint64(len(blobs))")
	const recover = "Database.Recover"
	ordered(recover, "db.modifyAllowed()", "if db.freezer == nil", "root = types.TrieRootHash(root)", "if !db.Recoverable(root)",
		"dl = db.tree.bottom()", "for dl.rootHash() != root", "readHistory(db.freezer, dl.stateID())", "dl.revert(h, loader)",
		"if err != nil { return err }", "db.tree.reset(dl)", "rawdb.DeleteTrieJournal(db.diskdb)",
		"truncateFromHead(db.diskdb, db.freezer, dl.stateID())")
	trim := branch("truncateFromHead", "return 0, fmt.Errorf(\"out of range").Cond.(*ast.BinaryExpr)
	require(trim.Op == token.LOR, "truncateFromHead")
	for _, guard := range []struct {
		name        string
		x           ast.Expr
		left, right string
	}{
		{"Above", trim.X, "ohead", "nhead"}, {"BelowTail", trim.Y, "nhead", "otail"},
	} {
		switch binary("truncateFromHead", guard.x, guard.left, guard.right) {
		case token.LSS:
			terms[guard.name] = "<"
		case token.LEQ:
			terms[guard.name] = "≤"
		default:
			panic("unexpected truncation guard")
		}
	}
	ordered("truncateFromHead", "if ohead == nhead", "rawdb.ReadStateHistoryMetaList(freezer, nhead+1, ohead-nhead)",
		"rawdb.DeleteStateID(batch, m.root)", "batch.Write()", "freezer.TruncateHead(nhead)")
}

func main() {
	// Database.Recover is defined both by the facade and by pathdb.
	read("triedb/database.go")
	ordered("Database.Recover", "db.backend.(*pathdb.Database)", "trie.NewMerkleLoader(db)", "pdb.Recover(target, loader)")
	for _, name := range []string{"common/types.go", "core/rawdb/accessors_state.go", "core/types/state_account.go",
		"trie/trie_reader.go", "trie/triestate/state.go", "triedb/pathdb/history.go",
		"triedb/pathdb/disklayer.go", "triedb/pathdb/database.go"} {
		read(name)
	}
	projectWire()
	projectLayout()
	projectApply()
	projectRecovery()
	t := template.Must(template.New("path").Option("missingkey=error").Parse(projection))
	if err := t.Execute(os.Stdout, terms); err != nil {
		panic(err)
	}
	fmt.Print("\n")
}

const projection = `-- Generated by project.go from history.go and the raw database accessors.
import HistoryValues

namespace Ghost.PathRecovery

def addressWidth : Nat := {{.AddressLength}}
def keyWidth : Nat := {{.HashLength}}
def accountWidth : Nat := {{.accountIndexSize}}
def slotWidth : Nat := {{.slotIndexSize}}
def headerWidth : Nat := {{.historyMetaSize}}
def version : UInt8 := {{.stateHistoryVersion}}

def putMeta (m : Meta) : Blob :=
  version :: (be keyWidth m.parent ++ be keyWidth m.root ++ be 8 m.block ++
    m.incomplete.flatMap (be addressWidth))

def getMeta (xs : Blob) : Option Meta :=
  match xs with
  | [] => none
  | tag :: bs =>
    if tag ≠ version ∨ bs.length + 1 < headerWidth ∨ (bs.length + 1 - headerWidth) % addressWidth ≠ 0 then none
    else
      let body := bs.drop keyWidth
      let rest := body.drop keyWidth
      let flags := rest.drop 8
      some ⟨number (bs.take keyWidth),number (body.take keyWidth),number (rest.take 8),
        chunks addressWidth number (flags.length / addressWidth) flags⟩

def putAccount (a : AccountIndex) : Blob :=
  be addressWidth a.address ++ be 1 a.size ++ be 4 a.offset ++ be 4 a.first ++ be 4 a.count

def getAccount (bs : Blob) : AccountIndex :=
  let body := bs.drop addressWidth
  let rest := body.drop 1
  let slots := rest.drop 4
  ⟨number (bs.take addressWidth),number (body.take 1),number (rest.take 4),
    number (slots.take 4),number (slots.drop 4)⟩

def putSlot (s : SlotIndex) : Blob :=
  be keyWidth s.key ++ be 1 s.size ++ be 4 s.offset

def getSlot (bs : Blob) : SlotIndex :=
  let body := bs.drop keyWidth
  ⟨number (bs.take keyWidth),number (body.take 1),number (body.drop 1)⟩

def archive (m : Meta) (s : Streams) : Archive :=
  ⟨putMeta m,s.accounts.flatMap putAccount,s.storage.flatMap putSlot,s.accountData,s.slotData⟩

def unarchive (a : Archive) : Option (Meta × Streams) :=
  match getMeta a.header with
  | none => none
  | some m =>
    if a.accountIndex.length % accountWidth ≠ 0 ∨ a.accountIndex.isEmpty ∨
       a.slotIndex.length % slotWidth ≠ 0 then none
    else some (m,⟨chunks accountWidth getAccount (a.accountIndex.length / accountWidth) a.accountIndex,
      chunks slotWidth getSlot (a.slotIndex.length / slotWidth) a.slotIndex,a.accountData,a.slotData⟩)

end Ghost.PathRecovery
-- Next module
-- Generated by project.go from the history encoder and decoder.
import HistoryWire

namespace Ghost.PathRecovery

def slotBytes (xs : List Slot) := xs.flatMap Slot.old

def slotIndexes (offset : Nat) : List Slot → List SlotIndex
  | [] => []
  | s :: xs => ⟨s.key,s.old.length,offset⟩ :: slotIndexes (offset + s.old.length) xs

def advance (c : Cursor) (e : Entry) : Cursor :=
  ⟨c.account + e.old.length,c.number + e.slots.length,c.storage + (slotBytes e.slots).length⟩

-- Canonical input omits empty per-account storage maps. With zero slots
-- the reader ignores the offset and produces no per-account map.
def accountIndex (c : Cursor) (e : Entry) : AccountIndex :=
  ⟨e.address,e.old.length,c.account,if e.slots.isEmpty then 0 else c.number,e.slots.length⟩

def encode (c : Cursor) : List Entry → Streams
  | [] => {}
  | e :: rest =>
    let next := encode (advance c e) rest
    ⟨accountIndex c e :: next.accounts,slotIndexes c.storage e.slots ++ next.storage,
      e.old ++ next.accountData,slotBytes e.slots ++ next.slotData⟩

structure ReadSlots where
  rows : List Slot
  remaining : List SlotIndex
  bytes : Blob
  offset : Nat
  deriving DecidableEq, Repr

-- Positions in the typed slot-index stream correspond to byte positions
-- after multiplication by the fixed entry width.
def readSlots (low : Key) (first expected offset : Nat) :
    Nat → List SlotIndex → Blob → Option ReadSlots
  | 0,rest,bs => some ⟨[],rest,bs,offset⟩
  | _+1,[],_ => none
  | n+1,s :: rest,bs =>
    if first * slotWidth {{.IndexGap}} expected * slotWidth ∨ low {{.SlotOrder}} s.key ∨ s.offset {{.SlotGap}} offset ∨ bs.length < s.size
    then none
    else (readSlots s.key (first+1) (expected+1) (offset+s.size) n rest (bs.drop s.size)).map
      (fun result => {result with rows := ⟨s.key,bs.take s.size⟩ :: result.rows})

def readEntries (last : Option Address) (c : Cursor) :
    List AccountIndex → List SlotIndex → Blob → Blob → Option (List Entry)
  | [],_,_,_ => some []
  | a :: rest,indexes,accounts,storage =>
    if last.any (fun prev => prev {{.AccountOrder}} a.address) ∨ a.offset {{.AccountGap}} c.account ∨ accounts.length < a.size then none
    else
      match readSlots 0 a.first c.number c.storage a.count indexes storage with
      | none => none
      | some got =>
        let next := Cursor.mk (c.account + a.size) (c.number + a.count) got.offset
        (readEntries (some a.address) next rest got.remaining (accounts.drop a.size) got.bytes).map
          (fun entries => ⟨a.address,accounts.take a.size,got.rows⟩ :: entries)

def writeHistory (h : History) := archive h.header (encode {} h.entries)

def readHistory (a : Archive) : Option History :=
  match unarchive a with
  | none => none
  | some (m,s) =>
    (readEntries none {} s.accounts s.storage s.accountData s.slotData).map (History.mk m)

def position (id : Nat) := id - 1

end Ghost.PathRecovery
-- Next module
-- Generated by project.go from triestate.Apply and diskLayer.revert.
import DeltaValues

namespace Ghost.PathRecovery

def nodeSlot (post : Storage) (s : Slot) : Storage :=
  if {{.SlotEmpty}} then put post s.key [] else put post s.key s.old

def nodeSlots (post : Storage) (xs : List Slot) : Storage := xs.foldl nodeSlot post

def nodeDelete (op : Operations) (post : Option Account) (xs : List Slot) :
    Except Error (Option Account) :=
  if post.isNone then .error .missing
  else if xs.any (fun s => {{.Unexpected}}) then .error .unexpected
  else if op.storage (nodeSlots (contents post) xs) {{.ClearRoot}} op.storage emptyStorage then .error .clear
  else .ok none

def nodeUpdate (op : Operations) (post : Option Account) (e : Entry) :
    Except Error (Option Account) :=
  match op.decode e.old with
  | none => .error .malformed
  | some previous =>
    let slots := nodeSlots (contents post) e.slots
    if op.storage slots {{.StorageRoot}} previous then .error .storage
    else .ok (some ⟨e.old,slots⟩)

def nodeRow (op : Operations) (post : Option Account) (e : Entry) :=
  if {{.RowEmpty}} then nodeDelete op post e.slots else nodeUpdate op post e

def nodeRows (op : Operations) (post : Image) : List Entry → Except Error Image
  | [] => .ok post
  | e :: rest =>
    match nodeRow op (post e.address) e with
    | .error err => .error err
    | .ok account => nodeRows op (put post e.address account) rest

def nodeApply (op : Operations) (parent : Root) (post : Image) (xs : List Entry) : Except Error Image :=
  match nodeRows op post xs with
  | .error err => .error err
  | .ok restored =>
    if op.world restored {{.GlobalRoot}} parent then .error .world else .ok restored

def nodeRevert (op : Operations) (d : Disk) (m : Meta) (rows : List Entry) : Except Error Disk :=
  if m.root {{.Current}} d.root then .error .head
  else if !m.incomplete.isEmpty then .error .incomplete
  else if d.id {{.ZeroID}} 0 then .error .zero
  else
    match nodeApply op m.parent d.state rows with
    | .error err => .error err
    | .ok restored => .ok ⟨d.id-1,m.parent,restored⟩

end Ghost.PathRecovery
-- Next module
-- Generated by project.go from pathdb.Recoverable and pathdb.Recover.
import HistoryLayout
import DeltaRules

namespace Ghost.PathRecovery

def batchSize (left : Nat) := min left {{.Chunk}}

-- Metadata arrives in increasing state-ID order. Only the parent linkage
-- and incomplete flag are checked here. The disk head is checked on revert.
def scan (base : Root) : List Archive → Option Root
  | [] => some base
  | a :: xs =>
    match getMeta a.header with
    | none => none
    | some m =>
      if m.parent {{.Parent}} base ∨ !m.incomplete.isEmpty then none else scan m.root xs

def recoverable (target : Root) (known : Option Nat) (head : Nat) (xs : List Archive) :=
  match known with
  | none => false
  | some id => decide (id {{.Below}} head) && (xs.length == head - id) && (scan target xs).isSome

abbrev Order := List Entry → List Entry

def readDelta (op : Operations) (order : Order) (d : Disk) (a : Archive) : Except Error Disk :=
  match readHistory a with
  | none => .error .missingHistory
  | some h => nodeRevert op d h.header (order h.entries)

-- Successfully reading, applying and persisting one parent installs that
-- disk layer before the next iteration. The retained archive list bounds
-- the walk, so a missing row cannot be used to manufacture a new layer.
def walk (op : Operations) (order : Order) (target : Root) (d : Disk) :
    List Archive → Except Error Disk
  | [] => if d.root = target then .ok d else .error .missingHistory
  | a :: xs =>
    if d.root = target then .ok d
    else
      match readDelta op order d a with
      | .error err => .error err
      | .ok prev => walk op order target prev xs

def nodeRecover (op : Operations) (order : Order) (target : Root)
    (known : Option Nat) (d : Disk) (xs : List Archive) :=
  if recoverable target known d.id xs then walk op order target d xs.reverse
  else .error .unrecoverable

abbrev StateIDs := Root → Option Nat

def eraseIDs (ids : StateIDs) : List Archive → Option StateIDs
  | [] => some ids
  | x :: xs =>
    match getMeta x.header with
    | none => none
    | some m => eraseIDs (put ids m.root none) xs

-- The selected rows are the returned suffix strictly above the new head.
-- Successful metadata writes and freezer truncation are external operations.
def nodeTrim (tail head target : Nat) (ids : StateIDs) (xs : List Archive) :=
  if head {{.Above}} target ∨ target {{.BelowTail}} tail then none
  else if head = target then some ids
  else eraseIDs ids xs

def retained (op : Operations) (order : Order) (target : Root) (d : Disk)
    (ids : StateIDs) (tail : Nat) (xs : List Archive) : Option (Disk × StateIDs) :=
  match nodeRecover op order target (ids target) d xs with
  | .error _ => none
  | .ok next =>
    let suffixRows := xs.drop (xs.length - (d.id - next.id))
    (nodeTrim tail d.id next.id ids suffixRows).map (fun index => (next,index))

end Ghost.PathRecovery`
