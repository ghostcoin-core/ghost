// Translate the small block iterator and sender scheduling grammar.
// Branch order, error indexes, channel operations and arguments are checked
// before emitting their counterparts in the Lean model.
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
)

func require(ok bool, msg string, args ...any) {
	if !ok {
		fmt.Fprintf(os.Stderr, "unsupported iteration AST: "+msg+"\n", args...)
		os.Exit(1)
	}
}

func text(n ast.Node) string {
	var b bytes.Buffer
	err := format.Node(&b, token.NewFileSet(), n)
	require(err == nil, "cannot print AST: %v", err)
	return b.String()
}

func expect(n ast.Node, want string) {
	got := text(n)
	require(got == want, "expected %q, found %q", want, got)
}

type methods map[string][]ast.Stmt

func parse(node, path, receiver string) methods {
	file, err := parser.ParseFile(token.NewFileSet(), filepath.Join(node, path), nil, 0)
	require(err == nil, "parse %s: %v", path, err)
	result := make(methods)
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || (fn.Recv != nil && text(fn.Recv.List[0].Type) != receiver) {
			continue
		}
		require(result[fn.Name.Name] == nil, "duplicate %s", fn.Name)
		result[fn.Name.Name] = fn.Body.List
	}
	return result
}

func (m methods) body(name string, n int) []ast.Stmt {
	b := m[name]
	require(len(b) == n, "%s has %d statements, want %d", name, len(b), n)
	return b
}

func branch(s ast.Stmt, n int) *ast.IfStmt {
	g, ok := s.(*ast.IfStmt)
	require(ok && g.Init == nil && g.Else == nil && len(g.Body.List) == n, "guard %s", text(s))
	return g
}

func declarations(s ast.Stmt, fields ...string) {
	a, ok := s.(*ast.DeclStmt)
	require(ok, "expected variable declaration")
	decl, ok := a.Decl.(*ast.GenDecl)
	require(ok && decl.Tok == token.VAR && len(decl.Specs) == len(fields), "variables")
	for i, field := range fields {
		expect(decl.Specs[i], field)
	}
}

func comparison(x ast.Expr, left, right string) string {
	e, ok := x.(*ast.BinaryExpr)
	require(ok, "comparison %s", text(x))
	expect(e.X, left)
	expect(e.Y, right)
	op := map[token.Token]string{token.GEQ: "≥", token.LEQ: "≤", token.GTR: ">", token.LSS: "<"}[e.Op]
	require(op != "", "comparison operator %v", e.Op)
	return op
}

type route struct {
	end, wait string
	action    string
}

func iteration(m methods, advance bool) route {
	name, pos, size := "peek", "it.index+1", 4
	if advance {
		name, pos, size = "next", "it.index", 5
	}
	s := m.body(name, size)
	exit := branch(s[0], size-3)
	end := comparison(exit.Cond, "it.index + 1", "len(it.chain)")
	if advance {
		expect(exit.Body.List[0], "it.index = len(it.chain)")
		expect(s[1], "it.index++")
	}
	expect(exit.Body.List[size-4], "return nil, nil")
	wait := branch(s[size-3], 1)
	index := "it.index"
	if !advance {
		index = "it.index + 1"
	}
	read := comparison(wait.Cond, "len(it.errors)", index)
	expect(wait.Body.List[0], "it.errors = append(it.errors, <-it.results)")
	failed := branch(s[size-2], 1)
	expect(failed.Cond, "it.errors["+pos+"] != nil")
	expect(failed.Body.List[0], "return it.chain["+pos+"], it.errors["+pos+"]")
	ret, ok := s[size-1].(*ast.ReturnStmt)
	require(ok && len(ret.Results) == 2, "%s success", name)
	expect(ret.Results[0], "it.chain["+pos+"]")
	var action string
	switch text(ret.Results[1]) {
	case "nil":
		action = "⟨none, false⟩"
	case "it.validator.ValidateBody(it.chain[" + pos + "])":
		action = "⟨validate block, true⟩"
	default:
		require(false, "%s success result %s", name, text(ret.Results[1]))
	}
	return route{end, read, action}
}

func iterator(m methods) {
	r, ok := m.body("newInsertIterator", 1)[0].(*ast.ReturnStmt)
	require(ok && len(r.Results) == 1, "iterator construction")
	ptr, ok := r.Results[0].(*ast.UnaryExpr)
	require(ok && ptr.Op == token.AND, "iterator address")
	lit, ok := ptr.X.(*ast.CompositeLit)
	require(ok && len(lit.Elts) == 5, "iterator fields")
	expect(lit.Type, "insertIterator")
	fields := []string{"chain: chain", "results: results", "errors: make([]error, 0, len(chain))", "index: -1", "validator: validator"}
	for i, want := range fields {
		expect(lit.Elts[i], want)
	}
	next, peek := iteration(m, true), iteration(m, false)
	require(next.end == peek.end && next.wait == peek.wait, "different guards in next and peek")
	require(peek.action == "⟨none, false⟩", "peek runs the body validator")
	fmt.Println(`def start (queue : List (Option ε)) : Cursor ε := ⟨0, [], queue⟩`)
	fmt.Println(`
def step (validate : α → Option ε) (block : α) (header : Option ε) : Decision ε :=
  match header with
  | some e => ⟨some e, false⟩
  | none => ` + next.action)
	fmt.Println(`
def inspectHeader (header : Option ε) : Decision ε :=
  match header with
  | some e => ⟨some e, false⟩
  | none => ` + peek.action)
	fmt.Println(`
def fetch (it : Cursor ε) : Cursor ε :=
  if it.cache.length ` + next.wait + ` it.offset then
    { it with cache := it.cache ++ it.queue.take 1, queue := it.queue.drop 1 }
  else it`)
	fmt.Println(`
-- Outer none means a requested handoff is unavailable in the input
-- prefix. A completed operation has an inner none at the end only.
def run (validate : α → Option ε) (chain : List α) (it : Cursor ε) (op : Op) :
    Option (Cursor ε × Reply α ε) :=
  if it.offset ` + next.end + ` chain.length then
    let pos := if op = .next then chain.length + 1 else it.offset
    some ({ it with offset := pos }, none)
  else do
    let read := fetch it
    let block ← chain[it.offset]?
    let header ← read.cache[it.offset]?
    match op with
    | .peek => some (read, some (block, inspectHeader header))
    | .next => some ({ read with offset := it.offset + 1 }, some (block, step validate block header))`)

	prev := m.body("previous", 2)
	g := branch(prev[0], 1)
	expect(g.Cond, "it.index < 1")
	expect(g.Body.List[0], "return nil")
	expect(prev[1], "return it.chain[it.index-1].Header()")
	cur := m.body("current", 2)
	g = branch(cur[0], 1)
	expect(g.Cond, "it.index == -1 || it.index >= len(it.chain)")
	expect(g.Body.List[0], "return nil")
	expect(cur[1], "return it.chain[it.index].Header()")
	expect(m.body("first", 1)[0], "return it.chain[0]")
	expect(m.body("remaining", 1)[0], "return len(it.chain) - it.index")
	expect(m.body("processed", 1)[0], "return it.index + 1")
	fmt.Println(`
def previous (chain : List α) (it : Cursor ε) : Option α :=
  if it.offset < 2 then none else chain[it.offset - 2]?

def current (chain : List α) (it : Cursor ε) : Option α :=
  if it.offset = 0 ∨ it.offset > chain.length then none else chain[it.offset - 1]?

def first (chain : List α) (nonempty : 0 < chain.length) : α := chain[0]

def remaining (chain : List α) (it : Cursor ε) : Nat := chain.length + 1 - it.offset

def processed (it : Cursor ε) : Nat := it.offset`)
}

func main() {
	require(len(os.Args) == 2, "expected node path")
	node := os.Args[1]
	fmt.Print(`-- Generated by project.go from the selected iterator and scheduling code.
import IterationSpec

namespace Ghost.Iteration
variable {α ε : Type}
`)
	iterator(parse(node, "core/blockchain_insert.go", "*insertIterator"))
	forwarding(parse(node, "core/blockchain.go", "*BlockChain"))
	taskSchedule(parse(node, "core/sender_cacher.go", "*txSenderCacher"))
	fmt.Println("\nend Ghost.Iteration")
}

// Check both the source of the header channel and its sole consumer at
// iterator construction. In particular the caller defers stopRecovery
// after deferring the verifier abort.
func wiring(m methods) {
	imports := m["insertChain"]
	i := -1
	for j, s := range imports {
		a, ok := s.(*ast.AssignStmt)
		if ok && len(a.Rhs) == 1 && text(a.Rhs[0]) == "bc.engine.VerifyHeaders(bc, headers, seals)" {
			require(i < 0, "duplicate header verification")
			i = j
		}
	}
	require(i >= 3 && i+5 < len(imports), "header verification wiring")
	expect(imports[i-3], "headers := make([]*types.Header, len(chain))")
	expect(imports[i-2], "seals := make([]bool, len(chain))")
	loop, ok := imports[i-1].(*ast.RangeStmt)
	require(ok && loop.Tok == token.DEFINE && len(loop.Body.List) == 2, "header range")
	expect(loop.Key, "i")
	expect(loop.Value, "block")
	expect(loop.X, "chain")
	expect(loop.Body.List[0], "headers[i] = block.Header()")
	expect(loop.Body.List[1], "seals[i] = verifySeals")
	expect(imports[i], "abort, results := bc.engine.VerifyHeaders(bc, headers, seals)")
	expect(imports[i+1], "defer close(abort)")
	expect(imports[i+2], "verified, stopRecovery := bc.recoverSendersAfterHeaders(chain, results)")
	expect(imports[i+3], "defer stopRecovery()")
	expect(imports[i+4], "it := newInsertIterator(chain, verified, bc.validator)")
	expect(imports[i+5], "block, err := it.next()")
}

func forwarding(m methods) {
	wiring(m)
	s := m.body("recoverSendersAfterHeaders", 3)
	declarations(s[0], "cacher = SenderCacher", "genesis = bc.genesisBlock.Hash()",
		"out = make(chan error, len(chain))", "stop = make(chan struct{})", "done = make(chan struct{})")
	worker, ok := s[1].(*ast.GoStmt)
	require(ok && len(worker.Call.Args) == 0, "forwarder")
	fn, ok := worker.Call.Fun.(*ast.FuncLit)
	require(ok && len(fn.Body.List) == 2, "forwarder body")
	expect(fn.Body.List[0], "defer close(done)")
	loop, ok := fn.Body.List[1].(*ast.RangeStmt)
	require(ok && loop.Tok == token.DEFINE && len(loop.Body.List) == 4, "forwarder range")
	expect(loop.Key, "_")
	expect(loop.Value, "block")
	expect(loop.X, "chain")
	b := loop.Body.List
	expect(b[0], "var err error")
	sel, ok := b[1].(*ast.SelectStmt)
	require(ok && len(sel.Body.List) == 2, "result select")
	read, ok := sel.Body.List[0].(*ast.CommClause)
	require(ok && len(read.Body) == 0, "result receive")
	expect(read.Comm, "err = <-results")
	stop, ok := sel.Body.List[1].(*ast.CommClause)
	require(ok && len(stop.Body) == 1, "stop receive")
	expect(stop.Comm, "<-stop")
	expect(stop.Body[0], "return")
	eligible := branch(b[2], 2)
	g, ok := eligible.Cond.(*ast.BinaryExpr)
	require(ok && g.Op == token.LAND, "recovery conjunction")
	expect(g.X, "err == nil")
	hasTransactions := comparison(g.Y, "len(block.Transactions())", "0")
	expect(eligible.Body.List[0], "signer := types.NewGhostAccountSigner(types.MakeSigner(bc.chainConfig, block.Number(), block.Time()), genesis)")
	expect(eligible.Body.List[1], "cacher.Recover(signer, block.Transactions())")
	expect(b[3], "out <- err")
	ret, ok := s[2].(*ast.ReturnStmt)
	require(ok && len(ret.Results) == 2, "forwarder return")
	expect(ret.Results[0], "out")
	join, ok := ret.Results[1].(*ast.FuncLit)
	require(ok && len(join.Body.List) == 2, "join")
	expect(join.Body.List[0], "close(stop)")
	expect(join.Body.List[1], "<-done")

	fmt.Println(`
def schedules (txs : Nat) (err : Option ε) : Bool :=
  err.isNone && decide (txs ` + hasTransactions + ` 0)

def frame (genesis : Nat) (count : α → Nat) (row : α × Option ε) : List (Event α ε) :=
  [.received row.1 row.2] ++
  (if schedules (count row.1) row.2 then [.recover genesis row.1] else []) ++
  [.publish row.2]

-- wins counts receives chosen by select before stop wins, or the
-- whole batch when the worker finishes without choosing stop.
def forward (genesis : Nat) (count : α → Nat) :
    Nat → List (α × Option ε) → List (Event α ε)
  | 0, _ => [.done]
  | _ + 1, [] => [.done]
  | wins + 1, row :: rows => frame genesis count row ++ forward genesis count wins rows`)
}

func taskSchedule(m methods) {
	s := m.body("Recover", 4)
	zero := branch(s[0], 1)
	expect(zero.Cond, "len(txs) == 0")
	expect(zero.Body.List[0], "return")
	expect(s[1], "tasks := cacher.threads")
	adjust := branch(s[2], 1)
	reduce := comparison(adjust.Cond, "len(txs)", "tasks * 4")
	expect(adjust.Body.List[0], "tasks = (len(txs) + 3) / 4")
	rangeLoop, ok := s[3].(*ast.ForStmt)
	require(ok && len(rangeLoop.Body.List) == 1, "task loop")
	expect(rangeLoop.Init, "i := 0")
	expect(rangeLoop.Cond, "i < tasks")
	expect(rangeLoop.Post, "i++")
	send, ok := rangeLoop.Body.List[0].(*ast.SendStmt)
	require(ok, "task send")
	expect(send.Chan, "cacher.tasks")
	addr, ok := send.Value.(*ast.UnaryExpr)
	require(ok && addr.Op == token.AND, "task address")
	task, ok := addr.X.(*ast.CompositeLit)
	require(ok && len(task.Elts) == 3, "task fields")
	expect(task.Type, "txSenderCacherRequest")
	expect(task.Elts[0], "signer: signer")
	expect(task.Elts[1], "txs: txs[i:]")
	expect(task.Elts[2], "inc: tasks")
	worker, ok := m.body("cache", 1)[0].(*ast.RangeStmt)
	require(ok && worker.Tok == token.DEFINE && worker.Value == nil && len(worker.Body.List) == 1, "task receiver")
	expect(worker.Key, "task")
	expect(worker.X, "cacher.tasks")
	walk, ok := worker.Body.List[0].(*ast.ForStmt)
	require(ok && len(walk.Body.List) == 1, "sender walk")
	expect(walk.Init, "i := 0")
	expect(walk.Cond, "i < len(task.txs)")
	expect(walk.Post, "i += task.inc")
	expect(walk.Body.List[0], "types.Sender(task.signer, task.txs[i])")
	fmt.Println(`
def taskCount (threads txs : Nat) : Nat :=
  if txs = 0 then 0 else if txs ` + reduce + ` threads * 4 then (txs + 3) / 4 else threads

def taskSlot (stride task round : Nat) : Nat := task + stride * round`)
}
