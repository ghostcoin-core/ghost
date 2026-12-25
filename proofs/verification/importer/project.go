// Project the ordinary import loop from the selected source. This is the
// path for a fresh block, excluding known, deferred and pruned branches.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"strings"
)

func text(n ast.Node) string {
	var out bytes.Buffer
	if err := format.Node(&out, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(out.String()), " ")
}

func expect(n ast.Node, s string) {
	if got := text(n); got != s {
		panic(fmt.Sprintf("review import step: %s, wanted %s", got, s))
	}
}

func method(f *ast.File, name string) []ast.Stmt {
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if ok && fn.Name.Name == name && fn.Recv != nil && text(fn.Recv.List[0].Type) == "*BlockChain" {
			return fn.Body.List
		}
	}
	panic("missing chain method " + name)
}

func main() {
	file, err := parser.ParseFile(token.NewFileSet(), os.Args[1], nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	entry := method(file, "InsertChain")
	expect(entry[len(entry)-1], "return bc.insertChain(chain, true, true)")
	direct := method(file, "InsertBlockWithoutSetHead")
	expect(direct[len(direct)-2], "_, err := bc.insertChain(types.Blocks{block}, true, false)")
	expect(direct[len(direct)-1], "return err")
	skip := method(file, "skipBlock")
	expect(skip[0], "if !errors.Is(err, ErrKnownBlock) { return false }")
	src := method(file, "insertChain")
	expect(src[0], "if bc.insertStopped() { return 0, nil }")
	expect(src[6], "abort, results := bc.engine.VerifyHeaders(bc, headers, seals)")
	expect(src[8], "verified, stopRecovery := bc.recoverSendersAfterHeaders(chain, results)")
	expect(src[10], "it := newInsertIterator(chain, verified, bc.validator)")
	expect(src[11], "block, err := it.next()")
	expect(src[12].(*ast.IfStmt).Cond, "bc.skipBlock(err, it)")
	for _, stmt := range src[13].(*ast.SwitchStmt).Body.List {
		clause := stmt.(*ast.CaseClause)
		if len(clause.List) != 1 {
			panic("unexpected import default")
		}
		switch text(clause.List[0]) {
		case "errors.Is(err, consensus.ErrPrunedAncestor)",
			"errors.Is(err, consensus.ErrFutureBlock) || (errors.Is(err, consensus.ErrUnknownAncestor) && bc.futureBlocks.Contains(it.first().ParentHash()))",
			"err != nil && !errors.Is(err, ErrKnownBlock)":
		default:
			panic("review error routing: " + text(clause.List[0]))
		}
	}
	loop := src[16].(*ast.ForStmt)
	expect(loop.Cond, "block != nil && err == nil || errors.Is(err, ErrKnownBlock)")
	expect(loop.Post, "block, err = it.next()")
	b := loop.Body.List
	expect(b[0], "if bc.insertStopped() { log.Debug(\"Abort during block processing\") break }")
	expect(b[1], "if BadHashes[block.Hash()] { bc.reportBlock(block, nil, ErrBannedHash) return it.index, ErrBannedHash }")
	expect(b[2].(*ast.IfStmt).Cond, "bc.skipBlock(err, it)")
	expect(b[4], "parent := it.previous()")
	expect(b[5], "if parent == nil { parent = bc.GetHeader(block.ParentHash(), block.NumberU64()-1) }")
	expect(b[6], "statedb, err := state.New(parent.Root, bc.stateCache, bc.snaps)")
	expect(b[7], "if err != nil { return it.index, err }")
	expect(b[13], "receipts, logs, usedGas, err := bc.processor.Process(block, statedb, bc.vmConfig)")
	expect(b[14], "if err != nil { bc.reportBlock(block, receipts, err) followupInterrupt.Store(true) return it.index, err }")
	validation := b[17].(*ast.IfStmt)
	expect(validation.Cond, "err != nil")
	expect(validation.Body, basicReport)
	check := validation.Init.(*ast.AssignStmt)
	expect(check.Lhs[0], "err")
	call := check.Rhs[0].(*ast.CallExpr)
	if len(check.Lhs) != 1 || len(check.Rhs) != 1 || check.Tok != token.DEFINE || len(call.Args) != 4 {
		panic("review validation assignment")
	}
	expect(call.Fun, "bc.validator.ValidateState")
	expect(call.Args[0], "block")
	expect(call.Args[1], "statedb")
	receipts := map[string]string{"receipts": "p.out.receipts", "nil": "[]"}[text(call.Args[2])]
	gas := map[string]string{"usedGas": "p.out.gas", "0": "0"}[text(call.Args[3])]
	if receipts == "" || gas == "" {
		panic("review state inputs")
	}
	store := b[35].(*ast.IfStmt)
	expect(store.Body, "{ err = bc.writeBlockWithState(block, receipts, statedb) }")
	expect(store.Else, "{ status, err = bc.writeBlockAndSetHead(block, receipts, logs, statedb, false) }")
	head := map[string]string{"!setHead": "c.setHead", "setHead": "!c.setHead"}[text(store.Cond)]
	if head == "" {
		panic("review publication branch")
	}
	expect(b[36], "followupInterrupt.Store(true)")
	expect(b[37], "if err != nil { return it.index, err }")
	expect(b[50], "if !setHead { bc.gcproc += proctime return it.index, nil }")
	expect(src[len(src)-1], "return it.index, err")
	fmt.Printf(layout, receipts, gas, head)
}

const basicReport = "{ bc.reportBlock(block, receipts, err) followupInterrupt.Store(true) return it.index, err }"

const layout = `-- Projected by project.go from the selected BlockChain.insertChain loop.
import ImportSpec

namespace Ghost.Import

def nodeImport (c : Candidate) : Decision :=
  match c.inspect.error with
  | some e => .stop e
  | none =>
    if c.stop then .stop .interrupted else
    if c.banned then .stop .banned else
    if !c.opens then .stop .parent else
    let p := c.process
    match p.failure with
    | some why => .stop (.processor why)
    | none =>
      let post := c.post { p.out with receipts := %s, gas := %s }
      match Validation.validateState post with
      | some why => .stop (.post why)
      | none => .write (%s) p.out

end Ghost.Import
`
