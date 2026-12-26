// Extract storage guards, cache ordering and byte constants from the pinned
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
		panic("state projection: " + name)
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
			if path != "common/types.go" || d.Tok != token.CONST {
				continue
			}
			for _, spec := range d.Specs {
				v := spec.(*ast.ValueSpec)
				if v.Names[0].Name == "HashLength" {
					terms["Width"] = decimal(v.Values[0])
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

func boolOp(name string, x ast.Expr, left, right string) string {
	switch binary(name, x, left, right) {
	case token.LAND:
		return "&&"
	case token.LOR:
		return "||"
	}
	panic("unexpected condition in " + name)
}

func flag(name string, x ast.Expr, key, lean string) string {
	if text(x) == key {
		return lean
	}
	require(text(x) == "!"+key, name)
	return "!" + lean
}

func inverted(name string, x ast.Expr, key, lean string) string {
	if text(x) == "!"+key {
		return lean
	}
	require(text(x) == key, name)
	return "!" + lean
}

func slotLookup(i int, number string) {
	const name = "stateObject.GetCommittedState"
	test := body(name).List[i].(*ast.IfStmt)
	init := test.Init.(*ast.AssignStmt)
	require(text(test.Body) == "{ return value }" && len(init.Lhs) == 2 && text(init.Lhs[0]) == "value" &&
		text(init.Lhs[1]) == text(test.Cond), name)
	switch text(init.Rhs[0]) {
	case "s.pendingStorage[key]":
		terms["Field"+number] = "pending"
		terms["Route"+number] = "pending"
	case "s.originStorage[key]":
		terms["Field"+number] = "origin"
		terms["Route"+number] = "cached"
	default:
		panic("unexpected storage cache")
	}
}

func projectSlots() {
	const obj = "stateObject."
	exact(obj+"GetState", "value, dirty := s.dirtyStorage[key] if dirty { return value } return s.GetCommittedState(key)")
	slotLookup(0, "One")
	slotLookup(1, "Two")
	read := obj + "GetCommittedState"
	erased := body(read).List[2].(*ast.IfStmt)
	require(text(erased.Init) == "_, destructed := s.db.stateObjectsDestruct[s.address]" &&
		text(erased.Body) == "{ return common.Hash{} }", read)
	terms["Cleared"] = flag(read, erased.Cond, "destructed", "cleared")
	ordered(read, "if s.db.snap != nil {", "s.db.snap.Storage(s.addrHash, crypto.Keccak256Hash(key.Bytes()))",
		"if len(enc) > 0 {", "rlp.Split(enc)", "value.SetBytes(content)",
		"if s.db.snap == nil || err != nil {", "tr, err := s.getTrie()", "tr.GetStorage(s.address, key.Bytes())",
		"value.SetBytes(val)", "s.originStorage[key] = value", "return value")
	setter := obj + "SetState"
	terms["NoWrite"] = compare(setter, body(setter).List[1].(*ast.IfStmt).Cond, "prev", "value")
	ordered(setter, "prev := s.GetState(key)", "{ return }", "s.db.journal.append(storageChange{",
		"account: &s.address,", "key: key,", "prevalue: prev,", "s.setState(key, value)")
	exact(obj+"setState", "s.dirtyStorage[key] = value")
	ordered(obj+"finalise", "for key, value := range s.dirtyStorage {", "s.pendingStorage[key] = value",
		"if len(s.dirtyStorage) > 0 { s.dirtyStorage = make(Storage) }")
	update := obj + "updateTrie"
	terms["Skip"] = compare(update, branch(update, "continue").Cond, "value", "s.originStorage[key]")
	terms["Delete"] = compare(update, branch(update, "if err := tr.DeleteStorage").Cond, "value", "common.Hash{}")
	first := branch(update, "if prev ==")
	require(text(first.Init) == "_, ok := origin[khash]", update)
	terms["Present"] = inverted(update, first.Cond, "ok", "current.first.isSome")
	ordered(update, "s.finalise(false)", "if len(s.pendingStorage) == 0 { return s.trie, nil }", "s.getTrie()",
		"for key, value := range s.pendingStorage {", "continue", "prev := s.originStorage[key]",
		"s.originStorage[key] = value", "tr.DeleteStorage(s.address, key[:])",
		"trimmed := common.TrimLeftZeroes(value[:])", "encoded, _ = rlp.EncodeToBytes(trimmed)",
		"tr.UpdateStorage(s.address, key[:], trimmed)", "s.db.storages[s.addrHash] = storage",
		"khash := crypto.HashData(s.db.hasher, key[:])", "storage[khash] = encoded",
		"s.db.storagesOrigin[s.address] = origin", "if prev == (common.Hash{}) { origin[khash] = nil",
		"rlp.EncodeToBytes(common.TrimLeftZeroes(prev[:]))", "origin[khash] = b",
		"s.pendingStorage = make(Storage)", "return tr, nil")
	ordered(obj+"updateRoot", "tr, err := s.updateTrie()", "if err != nil || tr == nil { return }", "s.data.Root = tr.Hash()")
	ordered(obj+"commit", "if s.trie == nil", "s.trie.Commit(false)", "s.data.Root = root")
}
func projectAccount() {
	const db = "StateDB."
	ordered(db+"Copy", "accountsOrigin: copySet(s.accountsOrigin),", "storagesOrigin: copy2DSet(s.storagesOrigin),")
	exact(db+"GetState", "stateObject := s.getStateObject(addr) if stateObject != nil { return stateObject.GetState(hash) } return common.Hash{}")
	exact(db+"GetCommittedState", "stateObject := s.getStateObject(addr) if stateObject != nil { return stateObject.GetCommittedState(hash) } return common.Hash{}")
	exact(db+"SetState", "stateObject := s.getOrNewStateObject(addr) if stateObject != nil { stateObject.SetState(key, value) }")
	ordered(db+"getStateObject", "s.getDeletedStateObject(addr)", "obj != nil && !obj.deleted { return obj }", "return nil")
	ordered(db+"getDeletedStateObject", "s.stateObjects[addr]", "s.snap.Account(", "s.trie.GetAccount(addr)", "newObject(")
	ordered(db+"getOrNewStateObject", "s.getStateObject(addr)", "if stateObject == nil", "s.createObject(addr)")
	create := db + "createObject"
	check := branch(create, "s.journal.append(createObjectChange")
	terms["Replaced"] = "a.live || a.cleared"
	if compare(create, check.Cond, "prev", "nil") != "=" {
		terms["Replaced"] = "!(a.live || a.cleared)"
	}
	ordered(create, "prev = s.getDeletedStateObject(addr)", "newobj = newObject(s, addr, nil)",
		"createObjectChange{account: &addr}", "if !prevdestruct { s.stateObjectsDestruct[prev.address] = prev.origin }",
		"resetObjectChange{", "prev: prev,", "prevdestruct: prevdestruct,", "prevStorage: s.storages[prev.addrHash],",
		"prevStorageOrigin: s.storagesOrigin[prev.address],", "delete(s.storages, prev.addrHash)",
		"delete(s.storagesOrigin, prev.address)", "s.setStateObject(newobj)")
	ordered(db+"CreateAccount", "s.createObject(addr)", "newObj.setBalance(prev.data.Balance)")
	ordered(db+"SelfDestruct", "s.getStateObject(addr)", "if stateObject == nil { return }",
		"s.journal.append(selfDestructChange{", "stateObject.markSelfdestructed()")
	exact("storageChange.revert", "s.getStateObject(*ch.account).setState(ch.key, ch.prevalue)")
	for _, entry := range []string{"storageChange", "selfDestructChange", "createObjectChange", "resetObjectChange", "nonceChange"} {
		exact(entry+".dirtied", "return ch.account")
	}
	ordered("journal.append", "j.entries = append(j.entries, entry)", "entry.dirtied()", "j.dirties[*addr]++")
	ordered("journal.revert", "for i := len(j.entries) - 1; i >= snapshot; i-- {", "j.entries[i].revert(statedb)",
		"j.dirties[*addr]--; j.dirties[*addr] == 0 { delete(j.dirties, *addr) }", "j.entries = j.entries[:snapshot]")
	ordered("createObjectChange.revert", "delete(s.stateObjects, *ch.account)")
	ordered("resetObjectChange.revert", "s.setStateObject(ch.prev)", "if !ch.prevdestruct { delete(s.stateObjectsDestruct, ch.prev.address) }",
		"s.storages[ch.prev.addrHash] = ch.prevStorage", "s.storagesOrigin[ch.prev.address] = ch.prevStorageOrigin")
	ordered(db+"Snapshot", "s.journal.length()", "return id")
	ordered(db+"RevertToSnapshot", "snapshot := s.validRevisions[idx].journalIndex", "s.journal.revert(s, snapshot)", "s.validRevisions = s.validRevisions[:idx]")
	final := db + "Finalise"
	cond := branch(final, "obj.deleted = true").Cond
	terms["Drop"] = boolOp(final, cond, "obj.selfDestructed", "(deleteEmptyObjects && obj.empty())")
	ordered(final, "for addr := range s.journal.dirties {", "if !exist { continue }", "obj.deleted = true",
		"s.stateObjectsDestruct[obj.address] = obj.origin", "delete(s.storages, obj.addrHash)",
		"delete(s.storagesOrigin, obj.address)", "obj.finalise(true)", "s.stateObjectsPending[addr] = struct{}{}",
		"s.stateObjectsDirty[addr] = struct{}{}", "s.clearJournalAndRefund()")
	root := db + "IntermediateRoot"
	terms["LiveRoot"] = inverted(root, branch(root, "obj.updateRoot()").Cond, "obj.deleted", "a.live")
	ordered(root, "s.Finalise(deleteEmptyObjects)", "for addr := range s.stateObjectsPending {", "obj.updateRoot()",
		"for addr := range s.stateObjectsPending {", "if obj := s.stateObjects[addr]; obj.deleted {",
		"s.deleteStateObject(obj)", "s.updateStateObject(obj)", "s.stateObjectsPending = make(map[common.Address]struct{})",
		"return s.trie.Hash()")
	ordered(db+"Commit", "if s.dbErr != nil", "s.IntermediateRoot(deleteEmptyObjects)", "s.handleDestruction(nodes)",
		"for addr := range s.stateObjectsDirty {", "if obj.deleted { continue }", "obj.commit()", "s.trie.Commit(true)",
		"s.db.TrieDB().Update(root, origin, block, nodes, set)", "s.originalRoot = root", "s.storages = make(",
		"s.storagesOrigin = make(", "return root, nil")
	ordered(db+"fastDeleteStorage", "s.snaps.StorageIterator(s.originalRoot, addrHash, common.Hash{})",
		"if size > storageDeleteLimit", "slots[iter.Hash()] = slot", "if stack.Hash() != root")
	ordered(db+"slowDeleteStorage", "s.db.OpenStorageTrie(s.originalRoot, addr, root, s.trie)",
		"tr.NodeIterator(nil)", "if size > storageDeleteLimit", "slots[common.BytesToHash(it.LeafKey())] = common.CopyBytes(it.LeafBlob())")
	ordered(db+"deleteStorage", "s.fastDeleteStorage(addrHash, root)", "if s.snap == nil || err != nil",
		"s.slowDeleteStorage(addr, addrHash, root)")
	destruction := db + "handleDestruction"
	terms["Limit"] = flag(destruction, branch(destruction, "incomplete[addr]").Cond, "aborted", "aborted")
	ordered(destruction, "if s.db.TrieDB().Scheme() == rawdb.HashScheme { return incomplete, nil }",
		"for addr, prev := range s.stateObjectsDestruct {", "if prev == nil", "continue",
		"if prev.Root == types.EmptyRootHash { continue }", "s.deleteStorage(addr, addrHash, prev.Root)",
		"incomplete[addr] = struct{}{}", "delete(s.storagesOrigin, addr)", "continue",
		"s.storagesOrigin[addr] = slots", "for key, val := range slots { s.storagesOrigin[addr][key] = val }")
}

func projectCalls() {
	ordered("applyTransaction", "evm.Reset(txContext, statedb)", "ApplyMessage(evm, msg, gp)", "if err != nil { return nil, err }",
		"config.IsEnabled(config.GetEIP161dTransition, blockNumber)", "if config.IsEnabled(config.GetEIP658Transition, blockNumber) {",
		"statedb.Finalise(eip161d)", "statedb.IntermediateRoot(eip161d)", "if result.Failed()", "receipt.Status = types.ReceiptStatusFailed",
		"receipt.Status = types.ReceiptStatusSuccessful", "return receipt, err")
	ordered("ApplyMessage", "NewStateTransition(evm, msg, gp).TransitionDb()")
	ordered("StateTransition.TransitionDb", "ret, st.gasRemaining, vmerr = st.evm.Call(sender, st.to(), msg.Data, st.gasRemaining, value)")
	ordered("EVM.Call", "snapshot := evm.StateDB.Snapshot()", "ret, err = run(evm, contract, input, false)", "if err != nil { evm.StateDB.RevertToSnapshot(snapshot)")
	ordered("run", "interpreter.CanRun(contract.Code)", "return interpreter.Run(contract, input, readOnly)")
	ordered("EVMInterpreter.Run", "in.evm.Config.Tracer.CaptureState(pc, op,", "operation.execute(&pc, in, callContext)")
	exact("Stack.Back", "return &st.data[st.len()-n-1]")
	exact("opSstore", "if interpreter.readOnly { return nil, ErrWriteProtection } loc := scope.Stack.pop() val := scope.Stack.pop() interpreter.evm.StateDB.SetState(scope.Contract.Address(), loc.Bytes32(), val.Bytes32()) return nil, nil")
}
func projectBytes() {
	exact("TrimLeftZeroes", "idx := 0 for ; idx < len(s); idx++ { if s[idx] != 0 { break } } return s[idx:]")
	exact("Hash.SetBytes", "if len(b) > len(h) { b = b[len(b)-HashLength:] } copy(h[HashLength-len(b):], b)")
	ordered("StateTrie.GetStorage", "t.trie.Get(t.hashKey(key))", "if err != nil || len(enc) == 0 { return nil, err }",
		"rlp.Split(enc)", "return content, err")
	ordered("StateTrie.UpdateStorage", "hk := t.hashKey(key)", "v, _ := rlp.EncodeToBytes(value)", "t.trie.Update(hk, v)")
	ordered("StateTrie.DeleteStorage", "hk := t.hashKey(key)", "return t.trie.Delete(hk)")
	ordered("EncodeToBytes", "buf.encode(val)", "return buf.makeBytes(), nil")
	ordered("makeWriter", "case kind == reflect.Slice && isByte(typ.Elem()): return writeBytes, nil")
	exact("writeBytes", "w.writeBytes(val.Bytes()) return nil")
	enc := "encBuffer.writeBytes"
	cond := body(enc).List[0].(*ast.IfStmt).Cond.(*ast.BinaryExpr)
	low := cond.Y.(*ast.BinaryExpr)
	require(cond.Op == token.LAND && text(cond.X) == "len(b) == 1" && low.Op == token.LEQ && text(low.X) == "b[0]", enc)
	terms["Low"] = decimal(low.Y)
	ordered(enc, "buf.str = append(buf.str, b[0])", "buf.encodeStringHeader(len(b))", "buf.str = append(buf.str, b...)")
	header := "encBuffer.encodeStringHeader"
	short := body(header).List[0].(*ast.IfStmt)
	require(text(short.Cond) == "size < 56", header)
	expr := short.Body.List[0].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[1].(*ast.BinaryExpr)
	require(expr.Op == token.ADD && text(expr.Y) == "byte(size)", header)
	terms["Tag"] = decimal(expr.X)
	var cases []ast.Expr
	ast.Inspect(body("readKind"), func(n ast.Node) bool {
		if c, ok := n.(*ast.CaseClause); ok && len(c.List) == 1 {
			cases = append(cases, c.List[0])
		}
		return true
	})
	for i, key := range []string{"Small", "Upper"} {
		test := cases[i].(*ast.BinaryExpr)
		require(test.Op == token.LSS && text(test.X) == "b", "readKind")
		terms[key] = decimal(test.Y)
	}
	ordered("readKind", "b := buf[0]", "k = Byte", "tagsize = 0", "contentsize = 1", "k = String",
		"tagsize = 1", "contentsize = uint64(b - 0x80)", "if contentsize == 1 && len(buf) > 1 && buf[1] < 128 {",
		"ErrCanonSize", "if contentsize > uint64(len(buf))-tagsize")
	ordered("Split", "readKind(b)", "return k, b[ts : ts+cs], b[ts+cs:], nil")
}

func main() {
	for _, name := range []string{
		"core/state/journal.go", "core/state/statedb.go", "core/state/state_object.go", "core/state_processor.go",
		"core/state_transition.go", "core/vm/instructions.go", "core/vm/evm.go", "core/vm/interpreter.go", "core/vm/stack.go",
		"common/bytes.go", "common/types.go", "trie/secure_trie.go", "rlp/raw.go", "rlp/encbuffer.go", "rlp/encode.go",
	} {
		read(name)
	}
	projectSlots()
	projectAccount()
	projectCalls()
	projectBytes()
	t := template.Must(template.New("state").Option("missingkey=error").Parse(projection))
	if err := t.Execute(os.Stdout, terms); err != nil {
		panic(err)
	}
	fmt.Print("\n")
}

const projection = `-- Generated by project.go from the state object and storage trie paths.
import SlotValues

namespace Ghost.StateFinal

def nodeCommitted (source : Backend) (cleared : Bool) (s : Slot) : Read :=
  match s.{{.FieldOne}} with
  | some v => ⟨v,.{{.RouteOne}},s⟩
  | none =>
    match s.{{.FieldTwo}} with
    | some v => ⟨v,.{{.RouteTwo}},s⟩
    | none =>
      if {{.Cleared}} then ⟨0,.cleared,s⟩
      else if source = .snapshot then ⟨s.base,.snapshot,{s with origin := some s.base}⟩
      else ⟨s.trie,.trie,{s with origin := some s.trie}⟩

def nodeGet (source : Backend) (cleared : Bool) (s : Slot) : Read :=
  match s.dirty with
  | some v => ⟨v,.dirty,s⟩
  | none => nodeCommitted source cleared s

def nodePut (s : Slot) (v : Word) := {s with dirty := some v}

def nodeSet (source : Backend) (cleared : Bool) (s : Slot) (v : Word) : Change :=
  let old := nodeGet source cleared s
  if old.value {{.NoWrite}} v then ⟨old.cell,none⟩
  else ⟨nodePut old.cell v,some old.value⟩

def nodeFinal (s : Slot) : Slot :=
  match s.dirty with
  | none => s
  | some v => {s with pending := some v,dirty := none}

def nodeUpdate (s : Slot) : Slot × Update :=
  let current := nodeFinal s
  match current.pending with
  | none => (current,.skip)
  | some v =>
    let previous := current.origin.getD 0
    let done := {current with pending := none}
    if v {{.Skip}} previous then (done,.skip) else
      let first := if {{.Present}} then current.first else some previous
      ({done with trie := v,origin := some v,staged := some v,first},
       if v {{.Delete}} 0 then .remove else .store v)

def nodeWrite (source : Backend) (cleared : Bool) (t : Table) (key : Key) (v : Word) :=
  let change := nodeSet source cleared (t key) v
  (put t key change.next, change.previous.map (fun prev => (key,prev)))

-- Chronological storageChange entries. Their reverse traversal uses foldr.
def nodeBatch (source : Backend) (cleared : Bool) (t : Table) : Writes → Table × Writes
  | [] => (t,[])
  | (k,v) :: xs =>
    let (after,entry) := nodeWrite source cleared t k v
    let (final,entries) := nodeBatch source cleared after xs
    (final,entry.toList ++ entries)

def nodeUndo (t : Table) (key : Key) (previous : Word) : Table :=
  put t key (nodePut (t key) previous)

def nodeRevert (t : Table) (entries : Writes) : Table :=
  entries.foldr (fun x state => nodeUndo state x.1 x.2) t

end Ghost.StateFinal
-- Next module
-- Generated by project.go from journal and StateDB control flow.
import StateValues
import SlotRules

namespace Ghost.StateFinal

def fresh (live : Bool) (disk : Key → Word) : Account :=
  ⟨live,false,false,fun k =>
    let v := if live then disk k else 0
    {base := v,trie := v}⟩

-- A deleted object's private maps are inaccessible through StateDB.
-- Its logical slot image is empty, with the old block base retained.
def clearedTable (a : Account) := fun k => ({base := (a.cells k).base} : Slot)

def reset (a : Account) : Account :=
  if {{.Replaced}} then ⟨true,true,a.waiting,clearedTable a⟩
  else fresh true zeroes

def remove (a : Account) : Account := ⟨false,true,true,clearedTable a⟩

def openNeeded (a : Account) (tx : Tx) :=
  tx.create || (!a.live && !tx.writes.isEmpty)

def opened (a : Account) (tx : Tx) := if openNeeded a tx then reset a else a

def nodeFinish (a : Account) (tx : Tx) (changed : Bool) (t : Table) : Account :=
  if a.live && changed then
    if tx.destruct {{.Drop}} (tx.clearEmpty && tx.empty) then remove a
    else {a with waiting := true,cells := fun k => nodeFinal (t k)}
  else {a with cells := t}

def nodeTx (source : Backend) (a : Account) (tx : Tx) : Account :=
  let pre := opened a tx
  let (t,entries) := nodeBatch source pre.cleared pre.cells tx.writes
  if tx.reverted then
    if openNeeded a tx then a else {pre with cells := nodeRevert t entries}
  else nodeFinish pre tx
    (openNeeded a tx || tx.destruct || tx.touched || !entries.isEmpty) t

def nodeRoot (a : Account) : Account :=
  if a.waiting then
    if {{.LiveRoot}} then {a with waiting := false,cells := fun k => (nodeUpdate (a.cells k)).1}
    else {a with waiting := false}
  else a

-- The path backend can overwrite the reset object's provisional
-- first value with the corresponding slot from the old account.
-- "aborted" means a deletion iterator reported its configured limit.
def nodeOrigin (path cleared aborted : Bool) (s : Slot) : Bool × Option Word :=
  if !path || !cleared then (false,s.first)
  else if {{.Limit}} then (true,none)
  else if s.base = 0 then (false,s.first) else (false,some s.base)

-- Successful Commit followed by opening the returned root. The external
-- store must faithfully make the resulting trie image available to New.
def nodeCommit (a : Account) : Account :=
  let after := nodeRoot a
  fresh after.live (fun k => (after.cells k).trie)

def nodeStep (source : Backend) (a : Account) : Step → Account
  | .tx tx => nodeTx source a tx
  | .root => nodeRoot a
  | .commit => nodeCommit a

def get (source : Backend) (a : Account) (k : Key) :=
  if a.live then (nodeGet source a.cleared (a.cells k)).value else 0

def getCommitted (source : Backend) (a : Account) (k : Key) :=
  if a.live then (nodeCommitted source a.cleared (a.cells k)).value else 0

end Ghost.StateFinal
-- Next module
-- Generated by project.go for fixed-width words and complete short RLP strings.
import SlotValues

namespace Ghost.StateFinal

abbrev Bytes := List UInt8

def width : Nat := {{.Width}}

def trim : Bytes → Bytes
  | [] => []
  | b :: bs => if b = 0 then trim bs else b :: bs

def pad (bs : Bytes) : Bytes := List.replicate (width - bs.length) 0 ++ bs

def singleLow : Bytes → Prop
  | [b] => b.toNat ≤ {{.Low}}
  | _ => False

instance (bs : Bytes) : Decidable (singleLow bs) := by
  unfold singleLow
  split <;> infer_instance

def encodeShort (bs : Bytes) : Bytes :=
  if singleLow bs then bs else UInt8.ofNat ({{.Tag}} + bs.length) :: bs

-- Consume a single complete item. A low byte needs no header, a tagged
-- singleton must not be a low byte, and the claimed size must match.
def splitShort : Bytes → Option Bytes
  | [] => none
  | b :: tail =>
    if b.toNat < {{.Small}} then
      if tail = [] then some [b] else none
    else if b.toNat < {{.Upper}} ∧ b.toNat - 128 = tail.length ∧ ¬singleLow tail then
      some tail
    else none

def zeroWord : Bytes := List.replicate width 0

def encodeWord (bs : Bytes) : Option Bytes :=
  if bs = zeroWord then none else some (encodeShort (trim bs))

def decodeWord : Option Bytes → Option Bytes
  | none => some zeroWord
  | some encoded => (splitShort encoded).map pad

def updateBytes (word : Word → Bytes) (old : Word) : Update → Option Bytes
  | .skip => encodeWord (word old)
  | .remove => none
  | .store v => some (encodeShort (trim (word v)))

end Ghost.StateFinal`
