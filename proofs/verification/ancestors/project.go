// Translate the pinned parent searches, block writes and replay
// decisions. Every control transfer and modeled argument is checked.
// A test overlay reuses the Go bodies with a recording backend.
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

func require(ok bool, msg string, args ...any) {
	if !ok {
		fmt.Fprintf(os.Stderr, "unsupported ancestor AST: "+msg+"\n", args...)
		os.Exit(1)
	}
}

func text(n ast.Node) string {
	var b bytes.Buffer
	err := format.Node(&b, token.NewFileSet(), n)
	require(err == nil, "print AST: %v", err)
	return b.String()
}

func expect(n ast.Node, expected string) {
	got := text(n)
	require(got == expected, "expected %q, found %q", expected, got)
}

func statements(block *ast.BlockStmt, count int) []ast.Stmt {
	require(block != nil && len(block.List) == count, "expected %d statements", count)
	return block.List
}

func branch(s ast.Stmt, init, cond string, n int) []ast.Stmt {
	g, ok := s.(*ast.IfStmt)
	require(ok && g.Else == nil && (g.Init == nil) == (init == ""), "branch %s", cond)
	if init != "" {
		expect(g.Init, init)
	}
	expect(g.Cond, cond)
	return statements(g.Body, n)
}

func checked(s ast.Stmt, call, ret string) {
	body := branch(s, "err := "+call, "err != nil", 1)
	expect(body[0], "return "+ret)
}

func boolean(x ast.Expr) string {
	value := text(x)
	require(value == "true" || value == "false", "expected boolean literal")
	return value
}

func literal(x ast.Expr) string {
	n, ok := x.(*ast.BasicLit)
	require(ok && n.Kind == token.INT, "integer literal")
	value, err := strconv.ParseUint(n.Value, 10, 64)
	require(err == nil, "integer range")
	return fmt.Sprint(value)
}

func declare(s ast.Stmt, fields ...string) {
	d, ok := s.(*ast.DeclStmt)
	require(ok, "variables")
	decl, ok := d.Decl.(*ast.GenDecl)
	require(ok && decl.Tok == token.VAR && len(decl.Specs) == len(fields), "variable count")
	for i, field := range fields {
		expect(decl.Specs[i], field)
	}
}

func warning(s ast.Stmt, level, title string) {
	stmt, ok := s.(*ast.ExprStmt)
	require(ok, "log statement")
	call, ok := stmt.X.(*ast.CallExpr)
	require(ok && len(call.Args) > 0, "log call")
	expect(call.Fun, "log."+level)
	expect(call.Args[0], strconv.Quote(title))
}

func reverseLoop(s ast.Stmt, n int) []ast.Stmt {
	f, ok := s.(*ast.ForStmt)
	require(ok && f.Init != nil && f.Post != nil, "reverse iteration")
	expect(f.Init, "i := len(hashes) - 1")
	expect(f.Cond, "i >= 0")
	expect(f.Post, "i--")
	return statements(f.Body, n)
}

func write(b []ast.Stmt) {
	expect(branch(b[0], "", "bc.insertStopped()", 1)[0], "return errInsertionInterrupted")
	expect(b[1], "batch := bc.db.NewBatch()")
	expect(b[2], "rawdb.WriteTd(batch, block.Hash(), block.NumberU64(), td)")
	expect(b[3], "rawdb.WriteBlock(batch, block)")
	failed := branch(b[4], "err := batch.Write()", "err != nil", 1)
	expect(failed[0], "log.Crit(\"Failed to write block into disk\", \"err\", err)")
	expect(b[5], "return nil")
}

func walk(s ast.Stmt, blocks bool) {
	f, ok := s.(*ast.ForStmt)
	require(ok && f.Init == nil && f.Post == nil, "parent walk")
	root, number, parent, read, zero, n := "parent.Root", "parent.Number.Uint64()", "parent.ParentHash", "GetHeader", "0", 4
	if blocks {
		root, number, parent, read, zero, n = "parent.Root()", "parent.NumberU64()", "parent.ParentHash()", "GetBlock", "common.Hash{}", 5
	}
	expect(f.Cond, "parent != nil && !bc.HasState("+root+")")
	b := statements(f.Body, n)
	recover := branch(b[0], "", "bc.stateRecoverable("+root+")", 2)
	checked(recover[0], "bc.triedb.Recover("+root+")", zero+", err")
	expect(recover[1], "break")
	expect(b[1], "hashes = append(hashes, parent.Hash())")
	expect(b[2], "numbers = append(numbers, "+number+")")
	expect(b[3], "parent = bc."+read+"("+parent+", "+number+"-1)")
	if blocks {
		stop := branch(b[4], "", "bc.insertStopped()", 2)
		warning(stop[0], "Debug", "Abort during blocks iteration")
		expect(stop[1], "return common.Hash{}, errInsertionInterrupted")
	}
}

func submit(s ast.Stmt, blocks, ret string) (string, string) {
	g, ok := s.(*ast.IfStmt)
	require(ok && g.Else == nil, "submit branch")
	expect(g.Cond, "err != nil")
	a, ok := g.Init.(*ast.AssignStmt)
	require(ok && a.Tok == token.DEFINE && len(a.Rhs) == 1 && len(a.Lhs) == 2, "submission")
	expect(a.Lhs[0], "_")
	expect(a.Lhs[1], "err")
	call, ok := a.Rhs[0].(*ast.CallExpr)
	require(ok && len(call.Args) == 3, "submit arguments")
	expect(call.Fun, "bc.insertChain")
	expect(call.Args[0], blocks)
	expect(statements(g.Body, 1)[0], "return "+ret+", err")
	return boolean(call.Args[1]), boolean(call.Args[2])
}

func recoverAncestors(b []ast.Stmt) {
	declare(b[0], "hashes []common.Hash", "numbers []uint64", "parent = block")
	walk(b[1], true)
	expect(branch(b[2], "", "parent == nil", 1)[0], "return common.Hash{}, errors.New(\"missing parent\")")
	body := reverseLoop(b[3], 4)
	stop := branch(body[0], "", "bc.insertStopped()", 2)
	warning(stop[0], "Debug", "Abort during blocks processing")
	expect(stop[1], "return common.Hash{}, errInsertionInterrupted")
	declare(body[1], "b *types.Block")
	g, ok := body[2].(*ast.IfStmt)
	require(ok && g.Init == nil, "tip choice")
	expect(g.Cond, "i == 0")
	expect(statements(g.Body, 1)[0], "b = block")
	prev, ok := g.Else.(*ast.BlockStmt)
	require(ok, "parent block fetch")
	expect(statements(prev, 1)[0], "b = bc.GetBlock(hashes[i], numbers[i])")
	seals, install := submit(body[3], "types.Blocks{b}", "b.ParentHash()")
	expect(b[4], "return block.Hash(), nil")
	fmt.Printf(`-- Generated by project.go from the selected node.
import AncestorSpec

namespace Ghost.Ancestors
open Ghost.Routing

def predecessor (b : Block) : Key := ⟨b.parentHash, b.key.height - 1⟩

def remember (b : Link) (rest : Trace Located) : Trace Located :=
  { rest with out := match rest.out with
    | .found anchor pending => .found anchor (b :: pending)
    | other => other }

def locate (m : Search) : List Link → Trace Located
  | [] => ⟨[], .lost⟩
  | b :: rest =>
    log [.state b.block.key] (
      if b.available then ⟨[], .found b.block.key []⟩
      else if b.recoverable then
        ⟨[.restore b.block.key], match b.restoreError with
          | some err => .failed err
          | none => .found b.block.key []⟩
      else log [.parent m (predecessor b.block)] (
        if m == .blocks && b.stopAfterLookup then ⟨[], .failed interrupted⟩
        else remember b (locate m rest)))

def replay (tip : Block) : List Link → Trace Recovery
  | [] => ⟨[], ⟨tip.key.hash, none⟩⟩
  | b :: rest =>
    if b.stopBeforeImport then ⟨[], ⟨0, some interrupted⟩⟩
    else
      let item := if rest.isEmpty then tip else b.block
      let reads := if rest.isEmpty then [] else [Action.load item.key]
      log (reads ++ [.submit [item.key] %s %s]) (
        if b.importError.isSome then ⟨[], ⟨item.parentHash, b.importError⟩⟩
        else replay tip rest)

def recover (tip : Link) (parents : List Link) : Trace Recovery :=
  let walk := locate .blocks (tip :: parents)
  log walk.actions (match walk.out with
    | .lost => ⟨[], ⟨0, some missing⟩⟩
    | .failed err => ⟨[], ⟨0, some err⟩⟩
    | .found _ pending => replay tip.block pending.reverse)

`, seals, install)
}

func bound(x ast.Expr, left string, product bool) (string, string) {
	e, ok := x.(*ast.BinaryExpr)
	require(ok, "comparison")
	expect(e.X, left)
	op := map[token.Token]string{token.GTR: ">", token.GEQ: "≥"}[e.Op]
	require(op != "", "threshold comparison")
	if !product {
		return op, literal(e.Y)
	}
	p, ok := e.Y.(*ast.BinaryExpr)
	require(ok && p.Op == token.MUL, "byte bound")
	q, ok := p.X.(*ast.BinaryExpr)
	require(ok && q.Op == token.MUL, "byte product")
	return op, literal(q.X) + " * " + literal(q.Y) + " * " + literal(p.Y)
}

func batches(b []ast.Stmt) {
	declare(b[6], "hashes []common.Hash", "numbers []uint64")
	expect(b[7], "parent := it.previous()")
	walk(b[8], false)
	expect(branch(b[9], "", "parent == nil", 1)[0], "return it.index, errors.New(\"missing parent\")")
	declare(b[10], "blocks []*types.Block", "memory uint64")
	body := reverseLoop(b[11], 4)
	expect(body[0], "block := bc.GetBlock(hashes[i], numbers[i])")
	expect(body[1], "blocks = append(blocks, block)")
	expect(body[2], "memory += block.Size()")
	g, ok := body[3].(*ast.IfStmt)
	require(ok && g.Init == nil && g.Else == nil, "flush condition")
	flush, ok := g.Cond.(*ast.BinaryExpr)
	require(ok && (flush.Op == token.LOR || flush.Op == token.LAND), "flush operator")
	countOp, n := bound(flush.X, "len(blocks)", false)
	memoryOp, memory := bound(flush.Y, "memory", true)
	h := statements(g.Body, 4)
	warning(h[0], "Info", "Importing heavy sidechain segment")
	seals, install := submit(h[1], "blocks", "0")
	expect(h[2], "blocks, memory = blocks[:0], 0")
	stop := branch(h[3], "", "bc.insertStopped()", 2)
	warning(stop[0], "Debug", "Abort during blocks processing")
	expect(stop[1], "return 0, nil")
	tail := branch(b[12], "", "len(blocks) > 0", 2)
	warning(tail[0], "Info", "Importing sidechain segment")
	expect(tail[1], "return bc.insertChain(blocks, "+seals+", "+install+")")
	expect(b[13], "return 0, nil")
	fmt.Printf(`def heavy (count : Nat) (memory : UInt64) : Bool :=
  decide (count %s %s) %s decide (memory %s %s)

def splitBatches (pending : List Block) (memory : UInt64) : List Block → List Batch
  | [] => if pending.length > 0 then [⟨pending, false⟩] else []
  | b :: rest =>
    let blocks := pending ++ [b]
    let size := memory + b.bytes
    if heavy blocks.length size then
      ⟨blocks, true⟩ :: splitBatches [] 0 rest
    else splitBatches blocks size rest

def requests (part : Batch) : List Action :=
  (part.blocks.map fun b => .load b.key) ++ [.submit (part.blocks.map Block.key) %s %s]

def send (call : RunBatch) : Nat → List Batch → Trace Answer
  | _, [] => ⟨[], ⟨0, none⟩⟩
  | n, part :: rest =>
    let result := call n part.blocks
    log (requests part) (
      if !part.heavy then ⟨[], result.result⟩
      else if result.result.err.isSome then ⟨[], ⟨0, result.result.err⟩⟩
      else if result.stopped then ⟨[], ⟨0, none⟩⟩
      else send call (n + 1) rest)

def rebuild (call : RunBatch) (i : Nat) (parents : List Link) : Trace Answer :=
  let walk := locate .headers parents
  log walk.actions (match walk.out with
    | .lost => ⟨[], ⟨i, some missing⟩⟩
    | .failed err => ⟨[], ⟨0, some err⟩⟩
    | .found _ pending => send call 0 (splitBatches [] 0 (pending.reverse.map Link.block)))

`, countOp, n, flush.Op.String(), memoryOp, memory, seals, install)
}

func sidechain(b []ast.Stmt) {
	declare(b[0], "externTd *big.Int", "lastBlock = block", "current = bc.CurrentBlock()")
	expect(b[1], "err := consensus.ErrPrunedAncestor")
	f, ok := b[2].(*ast.ForStmt)
	require(ok && f.Init == nil && f.Post != nil, "pruned scan")
	expect(f.Cond, "block != nil && errors.Is(err, consensus.ErrPrunedAncestor)")
	expect(f.Post, "block, err = it.next()")
	body := statements(f.Body, 5)
	g, ok := body[0].(*ast.IfStmt)
	require(ok && g.Init != nil && g.Else == nil, "canonical lookup")
	expect(g.Init, "number := block.NumberU64()")
	test, ok := g.Cond.(*ast.BinaryExpr)
	require(ok && (test.Op == token.GEQ || test.Op == token.GTR), "height guard")
	expect(test.X, "current.Number.Uint64()")
	expect(test.Y, "number")
	height := map[token.Token]string{token.GEQ: "≥", token.GTR: ">"}[test.Op]
	canonical := statements(g.Body, 3)
	expect(canonical[0], "canonical := bc.GetBlockByNumber(number)")
	reuse := branch(canonical[1], "", "canonical != nil && canonical.Hash() == block.Hash()", 2)
	expect(reuse[0], "externTd = bc.GetTd(block.Hash(), block.NumberU64())")
	expect(reuse[1], "continue")
	conflict := branch(canonical[2], "", "canonical != nil && canonical.Root() == block.Root()", 2)
	warning(conflict[0], "Warn", "Sidechain ghost-state attack detected")
	expect(conflict[1], "return it.index, errors.New(\"sidechain ghost-state attack\")")
	expect(branch(body[1], "", "externTd == nil", 1)[0], "externTd = bc.GetTd(block.ParentHash(), block.NumberU64()-1)")
	expect(body[2], "externTd = new(big.Int).Add(externTd, block.Difficulty())")
	write := branch(body[3], "", "!bc.HasBlock(block.Hash(), block.NumberU64())", 3)
	expect(write[0], "start := time.Now()")
	checked(write[1], "bc.writeBlockWithoutState(block, externTd)", "it.index, err")
	warning(write[2], "Debug", "Injected sidechain block")
	expect(body[4], "lastBlock = block")
	expect(b[3], "reorg, err := bc.forker.ReorgNeeded(current, lastBlock.Header())")
	expect(branch(b[4], "", "err != nil", 1)[0], "return it.index, err")
	stay := branch(b[5], "", "!reorg", 3)
	expect(stay[0], "localTd := bc.GetTd(current.Hash(), current.Number.Uint64())")
	warning(stay[1], "Info", "Sidechain written to disk")
	expect(stay[2], "return it.index, err")
	fmt.Printf(`def classify (head : UInt64) (b : Candidate) : Path :=
  if head %s b.link.block.key.height then
    match b.canonical with
    | none => .extend
    | some canon =>
      if canon.hash == b.link.block.key.hash then .reuse canon.storedTd
      else if canon.root == b.link.block.root then .reject
      else .extend
  else .extend

def extend (c : Cursor) (b : Candidate) : Trace Scan :=
  let block := b.link.block
  let total := c.td.getD b.parentTd + b.difficulty
  let read := if c.td.isNone then [Action.parentTd (predecessor block)] else []
  let updated := Scan.ready ⟨c.index + 1, some total, block.key, block.key⟩
  log read (if b.known then ⟨[], updated⟩
    else if b.writeStopped then ⟨[], .fail ⟨c.index, some interrupted⟩⟩
    else ⟨[.write block.key total], updated⟩)

def visit (head : UInt64) (c : Cursor) (b : Candidate) : Trace Scan :=
  match classify head b with
  | .reuse td =>
    ⟨[.canonicalTd b.link.block.key], .ready ⟨c.index + 1, td, c.last, b.link.block.key⟩⟩
  | .reject => ⟨[], .fail ⟨c.index, some repeatedRoot⟩⟩
  | .extend => extend c b

def scan (head : UInt64) : Cursor → List Candidate → Trace Scan
  | c, [] => ⟨[], .ready c⟩
  | c, b :: rest =>
    if (flags b.err).pruned then
      let seen := visit head c b
      log seen.actions (match seen.out with
        | .fail answer => ⟨[], .fail answer⟩
        | .ready next => scan head next rest)
    else ⟨[], .ready c⟩

def choose (src : Sources) (c : Cursor) : Trace Answer :=
  let choice := src.fork c.last
  log [.fork c.last] (if choice.err.isSome then ⟨[], ⟨c.index, choice.err⟩⟩
    else if !choice.needed then ⟨[], ⟨c.index, none⟩⟩
    else rebuild src.submit c.index (src.headers c.previous))

def side (src : Sources) (i : Nat) (first : Candidate) (rest : List Candidate) : Trace Answer :=
  let key := first.link.block.key
  let initial : Cursor := ⟨i, none, key, key⟩
  let start := { first with err := some (.supplied 0 { pruned := true }) }
  let processed := scan src.head initial (start :: rest)
  log processed.actions (match processed.out with
    | .fail err => ⟨[], err⟩
    | .ready done => choose src done)

end Ghost.Ancestors
`, height)
}

func main() {
	require(len(os.Args) == 2 || len(os.Args) == 3, "node path and optional fixture path")
	file, err := parser.ParseFile(token.NewFileSet(), filepath.Join(os.Args[1], "core/blockchain.go"), nil, 0)
	require(err == nil, "parse %v", err)
	methods := make(map[string]*ast.FuncDecl)
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Recv == nil || text(fn.Recv.List[0].Type) != "*BlockChain" {
			continue
		}
		require(methods[fn.Name.Name] == nil, "duplicate %s", fn.Name)
		methods[fn.Name.Name] = fn
	}
	side, detached, raw := methods["insertSideChain"], methods["recoverAncestors"], methods["writeBlockWithoutState"]
	require(side != nil && detached != nil && raw != nil, "ancestor helpers")
	write(statements(raw.Body, 6))
	recoverAncestors(statements(detached.Body, 5))
	body := statements(side.Body, 14)
	batches(body)
	sidechain(body)
	if len(os.Args) == 3 {
		fixture(os.Args[2], side, detached)
	}
}

// Change the receiver type and use a size observation in the fixture so
// threshold checks can run without allocating very large payloads.
func fixture(path string, side, detached *ast.FuncDecl) {
	src := `package core
import (
 "errors"
 "math/big"
 "time"

 "github.com/ethereum/go-ethereum/common"
 "github.com/ethereum/go-ethereum/consensus"
 "github.com/ethereum/go-ethereum/core/types"
 "github.com/ethereum/go-ethereum/log"
)
`
	for _, fn := range []*ast.FuncDecl{side, detached} {
		method := text(fn)
		require(strings.Count(method, "(bc *BlockChain)") == 1, "receiver")
		method = strings.Replace(method, "(bc *BlockChain)", "(bc *ancestorBackend)", 1)
		if fn == side {
			require(strings.Count(method, "memory += block.Size()") == 1, "size fixture")
			method = strings.Replace(method, "memory += block.Size()", "memory += bc.blockSize(block)", 1)
		}
		src += "\n" + method + "\n"
	}
	code, err := format.Source([]byte(src))
	require(err == nil, "fixture formatting: %v", err)
	require(os.WriteFile(path, code, 0600) == nil, "fixture write")
}
