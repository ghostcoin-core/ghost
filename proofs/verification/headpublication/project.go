// Translate the selected head writer, marker accessors and cache operations.
// Only this subset of the pinned Go syntax is accepted.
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
)

func require(ok bool, msg string) {
	if !ok {
		fmt.Fprintln(os.Stderr, "unsupported head AST:", msg)
		os.Exit(1)
	}
}

func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}

type source struct {
	fn     map[string]*ast.FuncDecl
	schema map[string]ast.Expr
}

func parse(path string) source {
	s := source{map[string]*ast.FuncDecl{}, map[string]ast.Expr{}}
	files := []string{
		"core/blockchain.go", "core/blockchain_reader.go", "core/headerchain.go",
		"core/rawdb/accessors_chain.go", "core/rawdb/accessors_indexes.go", "core/rawdb/schema.go",
		"core/rawdb/accessors_ghosttree.go", "core/rawdb/accessors_ghosttree_history.go",
		"core/ghosttree/roots.go", "core/types/block.go", "common/types.go", "log/root.go",
	}
	for _, name := range files {
		f, err := parser.ParseFile(token.NewFileSet(), filepath.Join(path, name), nil, parser.SkipObjectResolution)
		require(err == nil, name)
		for _, d := range f.Decls {
			switch decl := d.(type) {
			case *ast.FuncDecl:
				key := decl.Name.Name
				if decl.Recv != nil {
					key = text(decl.Recv.List[0].Type) + "." + key
				}
				s.fn[key] = decl
			case *ast.GenDecl:
				if name != "core/rawdb/schema.go" && name != "common/types.go" {
					continue
				}
				for _, row := range decl.Specs {
					if v, ok := row.(*ast.ValueSpec); ok && len(v.Values) == 1 && len(v.Names) == 1 {
						s.schema[v.Names[0].Name] = v.Values[0]
					}
				}
			}
		}
	}
	return s
}

func (s source) body(name string, count int) []ast.Stmt {
	f := s.fn[name]
	require(f != nil && len(f.Body.List) == count, name)
	return f.Body.List
}

func exact(stmts []ast.Stmt, expected ...string) {
	require(len(stmts) == len(expected), "statement count")
	for i, v := range expected {
		require(text(stmts[i]) == v, text(stmts[i]))
	}
}

func (s source) check(name string, expected ...string) {
	exact(s.body(name, len(expected)), expected...)
}

func (s source) key(name string) string {
	call, ok := s.schema[name].(*ast.CallExpr)
	require(ok && len(call.Args) == 1 && text(call.Fun) == "[]byte", name)
	raw, err := strconv.Unquote(text(call.Args[0]))
	require(err == nil && len(raw) > 0, name)
	var bytes []string
	for _, b := range []byte(raw) {
		bytes = append(bytes, strconv.Itoa(int(b)))
	}
	return "[" + strings.Join(bytes, ", ") + "]"
}

func (s source) rawKeys() {
	require(text(s.schema["HashLength"]) == "32", "hash width")
	s.check("Hash.Bytes", "return h[:]")
	s.check("BytesToHash", "var h Hash", "h.SetBytes(b)", "return h")
	s.check("*Hash.SetBytes", "if len(b) > len(h) { b = b[len(b)-HashLength:] }", "copy(h[HashLength-len(b):], b)")
	s.check("*Block.Transactions", "return b.transactions")
	s.check("*Block.Header", "return CopyHeader(b.header)")
	s.check("*Block.Number", "return new(big.Int).Set(b.header.Number)")
	s.check("*Block.NumberU64", "return b.header.Number.Uint64()")
	s.check("*Block.Hash", "if hash := b.hash.Load(); hash != nil { return hash.(common.Hash) }", "v := b.header.Hash()", "b.hash.Store(v)", "return v")
	s.check("encodeBlockNumber", "enc := make([]byte, 8)", "binary.BigEndian.PutUint64(enc, number)", "return enc")
	s.check("headerHashKey", "return append(append(headerPrefix, encodeBlockNumber(number)...), headerHashSuffix...)")
	s.check("txLookupKey", "return append(txLookupPrefix, hash.Bytes()...)")
	s.check("ghostRootIndexKey", "key := make([]byte, len(ghostRootIndexPrefix)+1+common.HashLength)",
		"copy(key, ghostRootIndexPrefix)", "key[len(ghostRootIndexPrefix)] = kind",
		"copy(key[len(ghostRootIndexPrefix)+1:], root[:])", "return key")
	s.check("Crit", "Root().Write(LevelCrit, msg, ctx...)", "os.Exit(1)")
}

func (s source) put(name, key, value string) {
	stmt, ok := s.body(name, 1)[0].(*ast.IfStmt)
	require(ok && stmt.Init != nil && stmt.Else == nil && text(stmt.Init) == "err := db.Put("+key+", "+value+")" && text(stmt.Cond) == "err != nil", name)
	require(len(stmt.Body.List) == 1, name)
	e, ok := stmt.Body.List[0].(*ast.ExprStmt)
	require(ok, name)
	c, ok := e.X.(*ast.CallExpr)
	require(ok && text(c.Fun) == "log.Crit" && len(c.Args) == 3 && text(c.Args[2]) == "err", name)
}

var markers = []struct{ suffix, key, tag string }{
	{"Header", "headHeaderKey", "header"}, {"FastBlock", "headFastBlockKey", "snap"}, {"Block", "headBlockKey", "block"},
}

func (s source) writes(stmts []ast.Stmt) string {
	choices := map[string]string{}
	for _, m := range markers {
		name := "WriteHead" + m.suffix + "Hash"
		s.put(name, m.key, "hash.Bytes()")
		choices["rawdb."+name+"(batch, block.Hash())"] = "[⟨." + m.tag + ", fixed 32 b.head.hash⟩]"
	}
	s.put("WriteCanonicalHash", "headerHashKey(number)", "hash.Bytes()")
	choices["rawdb.WriteCanonicalHash(batch, block.Hash(), block.NumberU64())"] = "[⟨.canonical b.head.number, fixed 32 b.head.hash⟩]"
	s.put("writeTxLookupEntry", "txLookupKey(hash)", "numberBytes")
	s.check("WriteTxLookupEntriesByBlock", "numberBytes := block.Number().Bytes()",
		"for _, tx := range block.Transactions() { writeTxLookupEntry(db, tx.Hash(), numberBytes) }")
	choices["rawdb.WriteTxLookupEntriesByBlock(batch, block)"] = "b.transactions.map (fun t => ⟨.tx t, minimal b.head.number⟩)"
	var entries []string
	for _, stmt := range stmts {
		name := text(stmt)
		require(choices[name] != "", name)
		entries = append(entries, choices[name])
		delete(choices, name)
	}
	require(len(choices) == 0, "missing marker")
	return strings.Join(entries, " ++\n  ")
}

func (s source) cache(stmts []ast.Stmt) string {
	s.check("*HeaderChain.SetCurrentHeader", "hc.currentHeader.Store(head)", "hc.currentHeaderHash = head.Hash()", "headHeaderGauge.Update(head.Number.Int64())")
	s.check("*HeaderChain.CurrentHeader", "return hc.currentHeader.Load().(*types.Header)")
	s.check("*BlockChain.CurrentHeader", "return bc.hc.CurrentHeader()")
	for _, suffix := range []string{"SnapBlock", "Block", "SafeBlock", "FinalBlock"} {
		s.check("*BlockChain.Current"+suffix, "return bc.current"+suffix+".Load()")
	}
	choices := map[string]string{
		"bc.syncTreeHistory(block.Header())":                  ".history h history",
		"bc.hc.SetCurrentHeader(block.Header())":              ".header h, .hash h.hash, .headerGauge h.number",
		"bc.currentSnapBlock.Store(block.Header())":           ".snap h",
		"headFastBlockGauge.Update(int64(block.NumberU64()))": ".snapGauge h.number",
		"bc.currentBlock.Store(block.Header())":               ".block h",
		"headBlockGauge.Update(int64(block.NumberU64()))":     ".blockGauge h.number",
	}
	var actions []string
	for _, stmt := range stmts {
		name := text(stmt)
		require(choices[name] != "", name)
		actions = append(actions, choices[name])
		delete(choices, name)
	}
	require(len(choices) == 0, "missing cache update")
	return strings.Join(actions[:2], ", ") + ",\n   " + strings.Join(actions[2:], ", ")
}

func (s source) writer() (string, string) {
	const name = "*BlockChain.writeHeadBlock"
	body := s.body(name, 14)
	require(text(s.fn[name].Type) == "func(block *types.Block)", name)
	exact(body[:1], "batch := bc.db.NewBatch()")
	exact(body[6:8], "bc.moveRootIndex(batch, block.Header())",
		"if err := batch.Write(); err != nil { log.Crit(\"Failed to update chain indexes and markers\", \"err\", err) }")
	s.check("*BlockChain.moveRootIndex",
		"if err := ghosttree.MoveRootIndex(bc.db, bc, batch, head); err != nil { "+
			"log.Error(\"Tree-root index not updated\", \"number\", head.Number, \"hash\", head.Hash(), \"err\", err) "+
			"if err := rawdb.DeleteGhostRootIndexHead(batch); err != nil { log.Crit(\"Failed to mark the tree-root index not ready\", \"err\", err) } }")
	s.check("*BlockChain.syncTreeHistory", "if bc.treeHistory == nil { return nil }",
		"err := bc.treeHistory.Sync(head, bc.treeRecords)",
		"if err != nil { log.Error(\"Tree history not updated\", \"number\", head.Number, \"hash\", head.Hash(), \"err\", err) }", "return err")
	return s.writes(body[1:6]), s.cache(body[8:])
}

func (s source) roots() {
	move := s.body("MoveRootIndex", 8)
	exact(move[3:], "if err != nil { return err }",
		"if move.clear { err := rawdb.IterateGhostRootHeights(db, func(kind uint8, root common.Hash, _ uint64) error { "+
			"return rawdb.DeleteGhostRootHeight(w, kind, root) }) if err != nil { return err } }",
		"for k := range move.deletes { if err := rawdb.DeleteGhostRootHeight(w, uint8(k.kind), k.root); err != nil { return err } }",
		"for k, number := range move.writes { if err := rawdb.WriteGhostRootHeight(w, uint8(k.kind), k.root, number); err != nil { return err } }",
		"return rawdb.WriteGhostRootIndexHead(w, head.Number.Uint64(), head.Hash())")
	s.check("WriteGhostRootHeight", "return db.Put(ghostRootIndexKey(kind, root), encodeBlockNumber(number))")
	s.check("DeleteGhostRootHeight", "return db.Delete(ghostRootIndexKey(kind, root))")
	s.check("WriteGhostRootIndexHead", "data := make([]byte, 8+common.HashLength)",
		"binary.BigEndian.PutUint64(data, number)", "copy(data[8:], hash[:])", "return db.Put(ghostRootIndexHeadKey, data)")
	s.check("DeleteGhostRootIndexHead", "return db.Delete(ghostRootIndexHeadKey)")
	s.check("readOptional", "ok, err := db.Has(key)", "if err != nil || !ok { return nil, err }", "return db.Get(key)")
	s.check("ReadGhostRootIndexHead", "data, err := readOptional(db, ghostRootIndexHeadKey)",
		"if err != nil || data == nil { return 0, common.Hash{}, false, err }",
		"if len(data) != 8+common.HashLength { return 0, common.Hash{}, false, fmt.Errorf(\"root index head of %d bytes\", len(data)) }",
		"return binary.BigEndian.Uint64(data), common.BytesToHash(data[8:]), true, nil")
}

// These reads depend on decoding header and body labels supplied by the
// storage model. The zero hash and a missing number both stop the lookup.
func (s source) reads() (string, string) {
	var heads []string
	for _, m := range markers {
		body := s.body("ReadHead"+m.suffix+"Hash", 3)
		exact(body[1:], "if len(data) == 0 { return common.Hash{} }", "return common.BytesToHash(data)")
		tag := ""
		for _, candidate := range markers {
			if text(body[0]) == "data, _ := db.Get("+candidate.key+")" {
				tag = candidate.tag
			}
		}
		require(tag != "", text(body[0]))
		label := strings.ToUpper(m.tag[:1]) + m.tag[1:]
		heads = append(heads, "def read"+label+"Hash (s : Store) := hashOf (s ."+tag+")")
	}
	s.check("ReadHeaderNumber", "data, _ := db.Get(headerNumberKey(hash))", "if len(data) != 8 { return nil }",
		"number := binary.BigEndian.Uint64(data)", "return &number")
	for _, part := range []string{"Block", "Header"} {
		hash, number := "head"+part+"Hash", "head"+part+"Number"
		s.check("ReadHead"+part, hash+" := ReadHead"+part+"Hash(db)",
			"if "+hash+" == (common.Hash{}) { return nil }",
			number+" := ReadHeaderNumber(db, "+hash+")", "if "+number+" == nil { return nil }",
			"return Read"+part+"(db, "+hash+", *"+number+")")
	}
	s.check("ReadBlock", "header := ReadHeader(db, hash, number)", "if header == nil { return nil }",
		"body := ReadBody(db, hash, number)", "if body == nil { return nil }",
		"return types.NewBlockWithHeader(header).WithBody(body.Transactions, body.Uncles).WithWithdrawals(body.Withdrawals)")
	s.check("*BlockChain.GetCanonicalHash", "return bc.hc.GetCanonicalHash(number)")
	s.check("*HeaderChain.GetCanonicalHash", "return rawdb.ReadCanonicalHash(hc.chainDb, number)")
	body := s.body("ReadCanonicalHash", 3)
	guard := ""
	for token, op := range map[string]string{"==": "=", "!=": "≠"} {
		if text(body[1]) == "db.ReadAncients(func(reader ethdb.AncientReaderOp) error { "+
			"data, _ = reader.Ancient(ChainFreezerHashTable, number) if len(data) "+token+" 0 { "+
			"data, _ = db.Get(headerHashKey(number)) } return nil })" {
			guard = op
		}
	}
	require(guard != "" && text(body[0]) == "var data []byte" && text(body[2]) == "return common.BytesToHash(data)", "ReadCanonicalHash")
	return strings.Join(heads, "\n"), guard
}

func (s source) transactions() string {
	body := s.body("ReadTxLookupEntry", 7)
	exact(body[:2], "data, _ := db.Get(txLookupKey(hash))", "if len(data) == 0 { return nil }")
	op := ""
	for token, lean := range map[string]string{"<": "<", "<=": "≤"} {
		if text(body[2]) == "if len(data) "+token+" common.HashLength { number := new(big.Int).SetBytes(data).Uint64() return &number }" {
			op = lean
		}
	}
	require(op != "", text(body[2]))
	exact(body[3:], "if len(data) == common.HashLength { return ReadHeaderNumber(db, common.BytesToHash(data)) }",
		"var entry LegacyTxLookupEntry",
		"if err := rlp.DecodeBytes(data, &entry); err != nil { log.Error(\"Invalid transaction lookup entry RLP\", \"hash\", hash, \"blob\", data, \"err\", err) return nil }",
		"return &entry.BlockIndex")
	s.check("ReadTransaction", "blockNumber := ReadTxLookupEntry(db, hash)",
		"if blockNumber == nil { return nil, common.Hash{}, 0, 0 }", "blockHash := ReadCanonicalHash(db, *blockNumber)",
		"if blockHash == (common.Hash{}) { return nil, common.Hash{}, 0, 0 }", "body := ReadBody(db, blockHash, *blockNumber)",
		"if body == nil { log.Error(\"Transaction referenced missing\", \"number\", *blockNumber, \"hash\", blockHash) return nil, common.Hash{}, 0, 0 }",
		"for txIndex, tx := range body.Transactions { if tx.Hash() == hash { return tx, blockHash, *blockNumber, uint64(txIndex) } }",
		"log.Error(\"Transaction not found\", \"number\", *blockNumber, \"hash\", blockHash, \"txhash\", hash)",
		"return nil, common.Hash{}, 0, 0")
	s.check("*BlockChain.GetTransactionLookup",
		"if item, exist := bc.txLookupCache.Get(hash); exist { return item.lookup, item.transaction, nil }",
		"tx, blockHash, blockNumber, txIndex := rawdb.ReadTransaction(bc.db, hash)",
		"if tx == nil { progress, err := bc.TxIndexProgress() if err != nil { return nil, nil, nil } "+
			"if !progress.Done() { return nil, nil, errors.New(\"transaction indexing still in progress\") } return nil, nil, nil }",
		"lookup := &rawdb.LegacyTxLookupEntry{BlockHash: blockHash, BlockIndex: blockNumber, Index: txIndex}",
		"bc.txLookupCache.Add(hash, txLookup{lookup: lookup, transaction: tx})", "return lookup, tx, nil")
	return op
}

func main() {
	s := parse(os.Args[1])
	s.rawKeys()
	s.roots()
	entries, cache := s.writer()
	heads, guard := s.reads()
	fmt.Print(strings.NewReplacer(
		"@header", s.key("headHeaderKey"), "@snap", s.key("headFastBlockKey"), "@block", s.key("headBlockKey"),
		"@index", s.key("ghostRootIndexHeadKey"), "@prefix", s.key("ghostRootIndexPrefix"),
		"@canonical", s.key("headerPrefix"), "@suffix", s.key("headerHashSuffix"), "@tx", s.key("txLookupPrefix"),
		"@entries", entries, "@cache", cache, "@reads", heads, "@guard", guard, "@width", s.transactions(),
	).Replace(layout))
}

const layout = `-- Generated by project.go from the node's head writer and accessors.
import HeadSpec

namespace Ghost.HeadPublication

def wire : Key → Bytes
  | .header => @header
  | .snap => @snap
  | .block => @block
  | .root => @index
  | .canonical n => @canonical ++ fixed 8 n ++ @suffix
  | .tx h => @tx ++ fixed 32 h

def rootPrefix : Bytes := @prefix

def entries (b : Block) : List Entry :=
  @entries

-- Only the root-index head is in the domain of this store. An empty
-- value at this key denotes its deletion.
def pending (b : Block) (i : Index) : List Entry :=
  entries b ++ [⟨.root, if i = .moved then fixed 8 b.head.number ++ fixed 32 b.head.hash else []⟩]

def record (es : List Entry) : List Action := .newBatch :: es.map Action.put

def prepare (b : Block) (i : Index) : List Action :=
  record (entries b) ++ [.move b.head] ++ (if i = .moved then [] else [.invalidate])

def update (h : Head) (history : History) : List Action :=
  [@cache]

def writeHeadBlock (b : Block) (c : Calls) : Result :=
  let n := c.putLimit.getD (entries b).length
  if n < (entries b).length then
    ⟨.putFailed n, record ((entries b).take (n+1))⟩
  else if c.index = .deleteFailed then
    ⟨.deleteFailed, prepare b c.index⟩
  else if c.batchFailed then
    ⟨.batchFailed, prepare b c.index ++ [.submit]⟩
  else
    ⟨.returned, prepare b c.index ++ [.submit, .ack] ++ update b.head c.history⟩

def currentHeader (m : Memory) := m.header
def currentSnap (m : Memory) := m.snap
def currentBlock (m : Memory) := m.block
def currentSafe (m : Memory) := m.safe
def currentFinal (m : Memory) := m.finalized

def hashOf (data : Bytes) := unpack data % 256^32
@reads

-- None means ReadAncients never called its callback. An empty ancient
-- value falls back to the key/value store.
def canonical (s : Store) (ancient : Nat → Option Bytes) (n : Nat) : Nat :=
  match ancient n with
  | none => 0
  | some data => hashOf (if data.length @guard 0 then s (.canonical n) else data)

def rootHead (s : Store) : Option Head :=
  let d := s .root
  if d.length = 8 + 32 then some ⟨unpack (d.take 8), hashOf (d.drop 8)⟩ else none

def readHeadHeader (s : Store) (d : Content) : Option Nat := do
  let hash := readHeaderHash s
  if hash = 0 then none else
    let n ← d.number hash
    d.header hash n

def readHeadBlock (s : Store) (d : Content) : Option (Nat × Nat) := do
  let hash := readBlockHash s
  if hash = 0 then none else
    let n ← d.number hash
    let header ← d.header hash n
    let body ← d.body hash n
    return (header, body)

def txHeight (s : Store) (d : Content) (legacy : Bytes → Option Nat) (t : Nat) : Option Nat :=
  let data := s (.tx t)
  if data.length = 0 then none
  else if data.length @width 32 then some (unpack data % 256^8)
  else if data.length = 32 then d.number (hashOf data)
  else legacy data

def readTransaction (s : Store) (d : Content) (ancient : Nat → Option Bytes)
    (legacy : Bytes → Option Nat) (t : Nat) : Option Location := do
  let n ← txHeight s d legacy t
  let hash := canonical s ancient n
  if hash = 0 then none else
    let body ← d.body hash n
    let ts := d.transactions body
    if t ∈ ts then some ⟨hash, n, ts.idxOf t⟩ else none

-- A missing progress observation stands for an error returned by TxIndexProgress.
def lookup (cached read : Option Location) (done : Option Bool) : Lookup :=
  match cached with
  | some item => .found item
  | none => match read with
    | some item => .found item
    | none => if done = some false then .indexing else .missing

-- On a successful cold lookup the reader adds this location to the cache.
def cacheFill (cached read : Option Location) : Option Location :=
  match cached with
  | some _ => none
  | none => read

end Ghost.HeadPublication
`
