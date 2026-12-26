// Extract the selected Go loops, return indices and writer order. The
// projection abstracts serialization, backend responses and fork choice.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

func require(ok bool, detail string) {
	if !ok {
		fmt.Fprintln(os.Stderr, "unsupported receipt import AST:", detail)
		os.Exit(1)
	}
}
func show(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}
func exact(stmts []ast.Stmt, want ...string) {
	require(len(stmts) == len(want), "statement count")
	for i, s := range want {
		require(show(stmts[i]) == s, show(stmts[i]))
	}
}

type source struct {
	fn        map[string]*ast.FuncDecl
	constants map[string]ast.Expr
}

func parse(dir string) source {
	s := source{map[string]*ast.FuncDecl{}, map[string]ast.Expr{}}
	for _, file := range []string{"core/blockchain.go", "core/rawdb/accessors_chain.go", "core/rawdb/freezer.go",
		"core/types/transaction.go", "ethdb/batch.go", "eth/downloader/downloader.go"} {
		f, err := parser.ParseFile(token.NewFileSet(), filepath.Join(dir, file), nil, parser.SkipObjectResolution)
		require(err == nil, file)
		for _, d := range f.Decls {
			switch decl := d.(type) {
			case *ast.FuncDecl:
				key := decl.Name.Name
				if decl.Recv != nil {
					key = show(decl.Recv.List[0].Type) + "." + key
				}
				s.fn[key] = decl
			case *ast.GenDecl:
				if decl.Tok != token.CONST {
					continue
				}
				for _, spec := range decl.Specs {
					if v, ok := spec.(*ast.ValueSpec); ok && len(v.Names) == 1 && len(v.Values) == 1 {
						s.constants[v.Names[0].Name] = v.Values[0]
					}
				}
			}
		}
	}
	return s
}

func (s source) nat(name string) string {
	expr := s.constants[name]
	require(expr != nil, name)
	value, err := types.Eval(token.NewFileSet(), nil, token.NoPos, show(expr))
	require(err == nil && value.Value != nil && value.Value.Kind() == constant.Int, name)
	n, ok := constant.Uint64Val(value.Value)
	require(ok, name)
	return strconv.FormatUint(n, 10)
}

func (s source) body(name string, count int) []ast.Stmt {
	f := s.fn[name]
	require(f != nil && len(f.Body.List) == count, name)
	return f.Body.List
}
func (s source) check(name string, expected ...string) {
	exact(s.body(name, len(expected)), expected...)
}

func closure(stmt ast.Stmt, name, sig string, count int) []ast.Stmt {
	a, ok := stmt.(*ast.AssignStmt)
	require(ok && a.Tok == token.DEFINE && len(a.Lhs) == 1 && show(a.Lhs[0]) == name && len(a.Rhs) == 1, name)
	f, ok := a.Rhs[0].(*ast.FuncLit)
	require(ok && show(f.Type) == sig && len(f.Body.List) == count, name)
	return f.Body.List
}

func each(stmt ast.Stmt, key, val, on string, count int) []ast.Stmt {
	loop, ok := stmt.(*ast.RangeStmt)
	require(ok && loop.Tok == token.DEFINE && show(loop.Key) == key && show(loop.Value) == val &&
		show(loop.X) == on && len(loop.Body.List) == count, show(stmt))
	return loop.Body.List
}

func choice(stmt ast.Node, pattern string, options map[string]string) string {
	raw := show(stmt)
	for src, output := range options {
		if raw == strings.ReplaceAll(pattern, "@", src) {
			return output
		}
	}
	require(false, raw)
	return ""
}

var relation = map[string]string{"<": "<", "<=": "≤", ">": ">", ">=": "≥"}

const bodySig = "func(blockChain types.Blocks, receiptChain []types.Receipts) (int, error)"

func (s source) input(body []ast.Stmt) string {
	exact(body[:5], "bc.wg.Add(1)", "defer bc.wg.Done()",
		"if len(blockChain) == 0 { return 0, nil }",
		`if len(receiptChain) < len(blockChain) { return len(receiptChain), fmt.Errorf("missing receipts for block at index %d", len(receiptChain)) }`,
		"split := 0")
	loop := each(body[5], "i", "block", "blockChain", 4)
	exact(loop[:1], `if block == nil { return i, fmt.Errorf("missing block at index %d", i) }`)
	exact(loop[1:2], "if i != 0 { prev := blockChain[i-1] "+
		"if prev.NumberU64() == math.MaxUint64 || block.NumberU64() != prev.NumberU64()+1 || block.ParentHash() != prev.Hash() { "+
		"log.Error(\"Non contiguous receipt insert\", \"number\", block.Number(), \"hash\", block.Hash(), \"parent\", block.ParentHash(), \"prevnumber\", prev.Number(), \"prevhash\", prev.Hash()) "+
		"return i, fmt.Errorf(\"non contiguous insert: item %d is #%d [%x..], item %d is #%d [%x..] (parent [%x..])\", "+
		"i-1, prev.NumberU64(), prev.Hash().Bytes()[:4], i, block.NumberU64(), block.Hash().Bytes()[:4], block.ParentHash().Bytes()[:4]) } }")
	cutover := choice(loop[2], "if block.NumberU64() @ ancientLimit { split = i + 1 }", relation)
	exact(each(loop[3], "txIndex", "tx", "block.Transactions()", 2),
		`if tx == nil { return i, fmt.Errorf("missing transaction at block index %d, transaction index %d", i, txIndex) }`,
		"if tx.Type() == types.BlobTxType && tx.BlobTxSidecar() != nil { "+
			"return i, fmt.Errorf(\"block #%d contains unexpected blob sidecar in tx at index %d\", block.NumberU64(), txIndex) }")
	s.check("*Transaction.BlobTxSidecar", "if blobtx, ok := tx.inner.(*BlobTx); ok { return blobtx.Sidecar }", "return nil")
	exact(body[6:9],
		"ancientBlocks, liveBlocks := blockChain[:split:split], blockChain[split:]",
		"ancientReceipts, liveReceipts := receiptChain[:split:split], receiptChain[split:len(blockChain):len(blockChain)]",
		"var ( stats = struct{ processed, ignored int32 }{} start = time.Now() size = int64(0) )")
	return cutover
}

func (s source) head(stmt ast.Stmt) string {
	f := closure(stmt, "updateHead", "func(head *types.Block) bool", 4)
	exact(f[:2], "if !bc.chainmu.TryLock() { return false }", "defer bc.chainmu.Unlock()")
	exact(f[3:], "return false")
	s.check("WriteHeadFastBlockHash", "if err := db.Put(headFastBlockKey, hash.Bytes()); err != nil { "+
		"log.Crit(\"Failed to store last fast block's hash\", \"err\", err) }")
	return choice(f[2], "if bc.CurrentHeader().Number.Cmp(head.Number()) @ 0 { "+
		"reorg, err := bc.forker.ReorgNeeded(bc.CurrentSnapBlock(), head.Header()) "+
		"if err != nil { log.Warn(\"Reorg failed\", \"err\", err) return false } else if !reorg { return false } "+
		"rawdb.WriteHeadFastBlockHash(bc.db, head.Hash()) bc.currentSnapBlock.Store(head.Header()) "+
		"headFastBlockGauge.Update(int64(head.NumberU64())) return true }", relation)
}

func (s source) ancient(stmt ast.Stmt) string {
	f := closure(stmt, "writeAncient", bodySig, 18)
	exact(f[:11], "first := blockChain[0]", "last := blockChain[len(blockChain)-1]",
		"if first.NumberU64() == 1 { if frozen, _ := bc.db.Ancients(); frozen == 0 { "+
			"td := bc.genesisBlock.Difficulty() writeSize, err := rawdb.WriteAncientBlocks(bc.db, []*types.Block{bc.genesisBlock}, []types.Receipts{nil}, td) "+
			"if err != nil { log.Error(\"Error writing genesis to ancients\", \"err\", err) return 0, err } size += writeSize log.Info(\"Wrote genesis to ancients\") } }",
		"if !bc.HasHeader(last.Hash(), last.NumberU64()) { return len(blockChain) - 1, fmt.Errorf(\"containing header #%d [%x..] unknown\", last.Number(), last.Hash().Bytes()[:4]) }",
		"td := bc.GetTd(first.Hash(), first.NumberU64())",
		`if td == nil { return 0, fmt.Errorf("missing total difficulty for first ancient block #%d", first.NumberU64()) }`,
		"writeSize, err := rawdb.WriteAncientBlocks(bc.db, blockChain, receiptChain, td)",
		"if err != nil { log.Error(\"Error importing chain data to ancients\", \"err\", err) return 0, err }",
		"size += writeSize", "if err := bc.db.Sync(); err != nil { return 0, err }",
		"previousSnapBlock := bc.CurrentSnapBlock().Number.Uint64()")
	rollback := choice(f[11], "if !updateHead(blockChain[len(blockChain)-1]) { "+
		"if _, err := bc.db.TruncateHead(@); err != nil { "+
		"log.Error(\"Can't truncate ancient store after failed insert\", \"err\", err) } return 0, errSideChainReceipts }",
		map[string]string{"previousSnapBlock + 1": "successor c.previousSnap", "previousSnapBlock": "c.previousSnap"})
	exact(f[12:],
		"var ( batch = bc.db.NewBatch() canonHashes = make(map[common.Hash]struct{}) )",
		"for _, block := range blockChain { canonHashes[block.Hash()] = struct{}{} if block.NumberU64() == 0 { continue } "+
			"rawdb.DeleteCanonicalHash(batch, block.NumberU64()) rawdb.DeleteBlockWithoutNumber(batch, block.Hash(), block.NumberU64()) }",
		"for _, nh := range rawdb.ReadAllHashesInRange(bc.db, first.NumberU64(), last.NumberU64()) { "+
			"if _, canon := canonHashes[nh.Hash]; !canon { rawdb.DeleteHeader(batch, nh.Hash, nh.Number) } }",
		"if err := batch.Write(); err != nil { return 0, err }", "stats.processed += int32(len(blockChain))", "return 0, nil")
	s.check("*Freezer.TruncateHead", "if f.readonly { return 0, errReadOnly }", "f.writeLock.Lock()",
		"defer f.writeLock.Unlock()", "oitems := f.frozen.Load()", "if oitems <= items { return oitems, nil }",
		"for _, table := range f.tables { if err := table.truncateHead(items); err != nil { return 0, err } }",
		"f.frozen.Store(items)", "return oitems, nil")
	return rollback
}

func (s source) freezer() string {
	s.check("WriteAncientBlocks", "var ( tdSum = new(big.Int).Set(td) stReceipts []*types.ReceiptForStorage )",
		"return db.ModifyAncients(func(op ethdb.AncientWriteOp) error { for i, block := range blocks { "+
			"stReceipts = stReceipts[:0] for _, receipt := range receipts[i] { stReceipts = append(stReceipts, (*types.ReceiptForStorage)(receipt)) } "+
			"header := block.Header() if i > 0 { tdSum.Add(tdSum, header.Difficulty) } "+
			"if err := writeAncientBlock(op, block, header, stReceipts, tdSum); err != nil { return err } } return nil })")
	f := s.body("writeAncientBlock", 7)
	exact(f[:1], "num := block.NumberU64()")
	exact(f[6:], "return nil")
	options := map[string]string{
		"err := op.AppendRaw(ChainFreezerHashTable, num, block.Hash().Bytes())": ".hash",
		"err := op.Append(ChainFreezerHeaderTable, num, header)":                ".header",
		"err := op.Append(ChainFreezerBodiesTable, num, block.Body())":          ".body",
		"err := op.Append(ChainFreezerReceiptTable, num, receipts)":             ".receipts",
		"err := op.Append(ChainFreezerDifficultyTable, num, td)":                ".difficulty",
	}
	var columns []string
	for _, statement := range f[1:6] {
		branch, ok := statement.(*ast.IfStmt)
		require(ok && branch.Init != nil && branch.Else == nil && show(branch.Cond) == "err != nil" && len(branch.Body.List) == 1, show(statement))
		call := show(branch.Init)
		require(options[call] != "", call)
		ret := show(branch.Body.List[0])
		require(strings.HasPrefix(ret, "return fmt.Errorf(") && strings.HasSuffix(ret, ", num, err)"), ret)
		columns = append(columns, options[call])
		delete(options, call)
	}
	return strings.Join(columns, ", ")
}

func (s source) erase() string {
	s.check("DeleteHeader", "deleteHeaderWithoutNumber(db, hash, number)",
		"if err := db.Delete(headerNumberKey(hash)); err != nil { log.Crit(\"Failed to delete hash to number mapping\", \"err\", err) }")
	options := map[string]string{
		"DeleteReceipts(db, hash, number)":            ".receipts k",
		"deleteHeaderWithoutNumber(db, hash, number)": ".header k",
		"DeleteBody(db, hash, number)":                ".body k",
		"DeleteTd(db, hash, number)":                  ".td k",
	}
	var parts []string
	for _, stmt := range s.body("DeleteBlockWithoutNumber", 4) {
		name := show(stmt)
		require(options[name] != "", name)
		parts = append(parts, options[name])
		delete(options, name)
	}
	return strings.Join(parts, ", ")
}

func (s source) live(stmt ast.Stmt) (string, string, string) {
	f := closure(stmt, "writeLive", bodySig, 5)
	exact(f[:1], "var ( skipPresenceCheck = false batch = bc.db.NewBatch() )")
	loop := each(f[1], "i", "block", "blockChain", 7)
	exact(loop[:1], "if bc.insertStopped() { return 0, errInsertionInterrupted }")
	s.check("*BlockChain.insertStopped", "return bc.procInterrupt.Load()")
	index := choice(loop[1], "if !bc.HasHeader(block.Hash(), block.NumberU64()) { "+
		"return @, fmt.Errorf(\"containing header #%d [%x..] unknown\", block.Number(), block.Hash().Bytes()[:4]) }",
		map[string]string{"split + i": "cut", "i": "0"})
	exact(loop[2:5], "if !skipPresenceCheck { if bc.HasBlock(block.Hash(), block.NumberU64()) { "+
		"stats.ignored++ continue } else { skipPresenceCheck = true } }",
		"rawdb.WriteBody(batch, block.Hash(), block.NumberU64(), block.Body())",
		"rawdb.WriteReceipts(batch, block.Hash(), block.NumberU64(), receiptChain[i])")
	threshold := choice(loop[5], "if batch.ValueSize() @ ethdb.IdealBatchSize { "+
		"if err := batch.Write(); err != nil { return 0, err } size += int64(batch.ValueSize()) batch.Reset() }", relation)
	exact(loop[6:], "stats.processed++")
	final := choice(f[2], "if batch.ValueSize() @ 0 { size += int64(batch.ValueSize()) "+
		"if err := batch.Write(); err != nil { return 0, err } }", relation)
	exact(f[3:], "updateHead(blockChain[len(blockChain)-1])", "return 0, nil")
	s.check("WriteBody", "data, err := rlp.EncodeToBytes(body)",
		"if err != nil { log.Crit(\"Failed to RLP encode body\", \"err\", err) }", "WriteBodyRLP(db, hash, number, data)")
	s.check("WriteBodyRLP", "if err := db.Put(blockBodyKey(number, hash), rlp); err != nil { log.Crit(\"Failed to store block body\", \"err\", err) }")
	s.check("WriteReceipts", "storageReceipts := make([]*types.ReceiptForStorage, len(receipts))",
		"for i, receipt := range receipts { storageReceipts[i] = (*types.ReceiptForStorage)(receipt) }",
		"bytes, err := rlp.EncodeToBytes(storageReceipts)",
		"if err != nil { log.Crit(\"Failed to encode block receipts\", \"err\", err) }",
		"if err := db.Put(blockReceiptsKey(number, hash), bytes); err != nil { log.Crit(\"Failed to store block receipts\", \"err\", err) }")
	return index, threshold, final
}

func dispatch(rest []ast.Stmt) {
	for i, part := range []string{"Ancient", "Live"} {
		label := strings.ToLower(part)
		exact(rest[i:i+1], "if len("+label+"Blocks) > 0 { if n, err := write"+part+
			"("+label+"Blocks, "+label+"Receipts); err != nil { if err == errInsertionInterrupted { return 0, nil } return n, err } }")
	}
	exact(rest[2:], "var ( head = blockChain[len(blockChain)-1] context = []interface{}{\"count\", stats.processed, "+
		"\"elapsed\", common.PrettyDuration(time.Since(start)), \"number\", head.Number(), \"hash\", head.Hash(), "+
		"\"age\", common.PrettyAge(time.Unix(int64(head.Time()), 0)), \"size\", common.StorageSize(size)} )",
		"if stats.ignored > 0 { context = append(context, []interface{}{\"ignored\", stats.ignored}...) }",
		"log.Debug(\"Imported new block receipts\", context...)", "return 0, nil")
}

func (s source) downloader() {
	f := s.body("*Downloader.commitSnapSyncData", 9)
	exact(f[:1], "if len(results) == 0 { return nil }")
	exact(f[4:], "blocks := make([]*types.Block, len(results))", "receipts := make([]types.Receipts, len(results))",
		"for i, result := range results { blocks[i] = types.NewBlockWithHeader(result.Header).WithBody(result.Transactions, result.Uncles).WithWithdrawals(result.Withdrawals) receipts[i] = result.Receipts }",
		"if index, err := d.blockchain.InsertReceiptChain(blocks, receipts, d.ancientLimit); err != nil { "+
			"log.Debug(\"Downloaded item processing failed\", \"number\", results[index].Header.Number, \"hash\", results[index].Header.Hash(), \"err\", err) "+
			"return fmt.Errorf(\"%w: %v\", errInvalidChain, err) }", "return nil")
	pivot := s.body("*Downloader.commitPivotBlock", 6)
	exact(pivot[:1], "block := types.NewBlockWithHeader(result.Header).WithBody(result.Transactions, result.Uncles).WithWithdrawals(result.Withdrawals)")
	exact(pivot[2:3], "if _, err := d.blockchain.InsertReceiptChain([]*types.Block{block}, []types.Receipts{result.Receipts}, d.ancientLimit); err != nil { return err }")
}

func main() {
	s := parse(os.Args[1])
	const name = "*BlockChain.InsertReceiptChain"
	body := s.body(name, 18)
	require(show(s.fn[name].Type) == "func(blockChain types.Blocks, receiptChain []types.Receipts, ancientLimit uint64) (int, error)", name)
	s.downloader()
	cut := s.input(body)
	height := s.head(body[9])
	rollback := s.ancient(body[10])
	index, threshold, final := s.live(body[11])
	dispatch(body[12:])
	fmt.Print(strings.NewReplacer("@limit", s.nat("IdealBatchSize"), "@blob", s.nat("BlobTxType"),
		"@cut", cut, "@height", height, "@rollback", rollback, "@index", index, "@threshold", threshold,
		"@final", final, "@columns", s.freezer(), "@erase", s.erase()).Replace(layout))
}

const layout = `-- Generated by project.go from InsertReceiptChain and its selected helpers.
import ReceiptImportSpec

namespace Ghost.ReceiptImport

def limitBytes : Nat := @limit

def successor (n : Nat) := (n + 1) % 2^64

def linked (prev p : Block) : Bool :=
  prev.key.number + 1 < 2^64 && p.key.number == successor prev.key.number &&
    p.parent == prev.key.hash

def unexpected (tx : Tx) : Bool := tx.kind == @blob && tx.sidecar

def invalid (tx : Tx) : Bool := !tx.present || unexpected tx

def validate (prev : Option Block) (i : Nat) : List Pair → Option (Nat × Fault)
  | [] => none
  | p :: rest =>
    if !p.1.present then some (i, .absentBlock)
    else if (prev.map (fun last => !linked last p.1)).getD false then some (i, .discontinuity i)
    else match p.1.transactions.findIdx? invalid with
      | some j =>
        let found := (p.1.transactions[j]?.map Tx.present).getD false
        some (i, if found then .sidecar p.1.key j else .absentTx j)
      | none => validate (some p.1) (i+1) rest

def cold (limit : Nat) (p : Pair) := decide (p.1.key.number @cut limit)

-- After each qualifying block the bound is its position plus one.
def scan (limit : Nat) : List Pair → Nat → Nat → Nat
  | [], _, cut => cut
  | p :: ps, i, cut => scan limit ps (i+1) (if cold limit p then i+1 else cut)

def splitAtLimit (limit : Nat) (xs : List Pair) := scan limit xs 0 0

-- Independent specification of the two slices.
def ancientPart (limit : Nat) (xs : List Pair) := xs.filter (cold limit)
def livePart (limit : Nat) (xs : List Pair) := xs.filter (fun p => !cold limit p)

def fetched (items : List Pair) := ((items.map Prod.fst), (items.map Prod.snd))

def updateHead (c : Choice) (tip : Key) : Update :=
  if !c.lock then ⟨false, [.lock]⟩
  else
    let check := [Event.lock, .compare c.headerHeight tip]
    if c.headerHeight @height tip.number then
      let called := check ++ [Event.choose c.snap tip]
      if c.failed || !c.selected then ⟨false, called ++ [.unlock]⟩
      else ⟨true, called ++ [.mark tip.hash, .cache tip, .gauge tip.number, .unlock]⟩
    else ⟨false, check ++ [.unlock]⟩

def columns : List Column := [@columns]

def remaining (td : Nat) : List Pair → List Frozen
  | [] => []
  | p :: rest =>
    let next := td + p.1.difficulty
    ⟨p, next⟩ :: remaining next rest

def rows (first : Pair) (rest : List Pair) (td : Nat) : List Frozen :=
  ⟨first, td⟩ :: remaining td rest

def removeBlock (p : Pair) : List Delete :=
  let k := p.1.key
  if k.number = 0 then [] else
    [.canonical k.number, @erase]

def removeOther (hashes : List Nat) (k : Key) : List Delete :=
  if k.hash ∈ hashes then [] else [.header k, .number k.hash]

def cleanup (xs : List Pair) (found : List Key) : List Delete :=
  xs.flatMap removeBlock ++ found.flatMap (removeOther (xs.map fun p => p.1.key.hash))

def afterSync (c : Ancient) (xs : List Pair) (tip : Key) : Result :=
  let u := updateHead c.choice tip
  before (.previous c.previousSnap :: u.actions) <|
    if !u.published then
      ⟨0, some .side, [.truncate (@rollback) c.truncateError]⟩
    else attempt (.cleanup (cleanup xs c.hashes)) c.cleanupError (ok [])

def appendAncient (c : Ancient) (p : Pair) (ps : List Pair) (last : Pair) : Result :=
  if !last.1.access.header then fail (.missing last.1.key) ps.length
  else if !c.hasTotal then fail .noTotal
  else attempt (.freeze (rows p ps c.firstTD)) c.appendError <|
    attempt .sync c.syncError <| afterSync c (p :: ps) last.1.key

def writeAncient (c : Ancient) : List Pair → Result
  | [] => ok []
  | p :: ps =>
    let next := appendAncient c p ps (ps.getLast?.getD p)
    if p.1.key.number = 1 ∧ c.frozen = 0 then
      attempt (.freeze [⟨(c.genesis, []), c.genesis.difficulty⟩]) c.genesisError next
    else next

-- For a successful TruncateHead the freezer preserves its old size
-- when that size is already at or below the requested limit.
def truncated (old target : Nat) := if old ≤ target then old else target

structure Buffer where
  pairs : List Pair := []
  bytes : Nat := 0
  deriving DecidableEq

def add (batch : Buffer) (p : Pair) : Buffer :=
  ⟨batch.pairs ++ [p], batch.bytes + p.1.access.bytes⟩

def full (batch : Buffer) := decide (batch.bytes @threshold limitBytes)

def nextBuffer (batch : Buffer) := if full batch then ({} : Buffer) else batch

def flush (batch : Buffer) (err : Option Fault) (reset : Bool) (next : Result) :=
  attempt (.write batch.pairs batch.bytes) err <|
    before (.ack batch.pairs :: if reset then [.reset] else []) next

def stage (skip : Bool) (batch : Buffer) (p : Pair) (next : Result) : Result :=
  let keys := [Event.body p.1.key, .receipts p]
  let queued := add batch p
  before (if skip then keys else .absent p.1.key :: keys) <|
    if full queued then flush queued p.1.access.flushError true next else next

def finish (c : Live) (tip : Key) (batch : Buffer) :=
  let result := ok (updateHead c.choice tip).actions
  if batch.bytes @final 0 then flush batch c.lastError false result else result

def liveLoop (c : Live) (tip : Key) (i : Nat) (skip : Bool) (batch : Buffer) : List Pair → Result
  | [] => finish c tip batch
  | p :: ps =>
    if p.1.access.stopped then fail .interrupted
    else if !p.1.access.header then fail (.missing p.1.key) i
    else if !skip && p.1.access.known then
      before [.ignore p] (liveLoop c tip (i+1) false batch ps)
    else stage skip batch p (liveLoop c tip (i+1) true (nextBuffer (add batch p)) ps)

def writeLive (c : Live) (start : Nat) : List Pair → Result
  | [] => ok []
  | p :: ps => liveLoop c (ps.getLast?.getD p).1.key start false {} (p :: ps)

-- The caller tests direct error equality and returns immediately on the
-- sentinel, including when it occurs in the ancient phase.
def handle (r : Result) (next : Result) : Result :=
  match r.error with
  | none => before r.actions next
  | some e => if e = .interrupted then ok r.actions else r

def run (c : Calls) (xs : List Pair) : Result :=
  match validate none 0 xs with
  | some (i,e) => fail e i
  | none =>
    let cut := splitAtLimit c.limit xs
    handle (writeAncient c.ancient (xs.take cut))
      (handle (writeLive c.live @index (xs.drop cut)) (ok []))

def guarded (r : Result) : Result :=
  { r with actions := .enter :: (r.actions ++ [.leave]) }

def call (c : Calls) (bs : List Block) (rs : List Group) : Result :=
  guarded (if bs = [] then ok []
           else if rs.length < bs.length then fail .short rs.length
           else run c (bs.zip rs))

end Ghost.ReceiptImport
`
