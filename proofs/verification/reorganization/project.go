// Interpret the guarded loops that produce the replacement and cleanup
// plan. Reject changes to the other operations in the projected statements.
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

func show(node ast.Node) string {
	var s bytes.Buffer
	if err := format.Node(&s, token.NewFileSet(), node); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(s.String()), " ")
}

func require(node ast.Node, expected string) {
	if got := show(node); got != strings.Join(strings.Fields(expected), " ") {
		panic("review reorganization statement " + got)
	}
}

func body(path, name string, size int) []ast.Stmt {
	f, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	var found []ast.Stmt
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Name.Name != name {
			continue
		}
		if found != nil || fn.Body == nil || len(fn.Body.List) != size {
			panic("review reorganization " + name)
		}
		if name == "reorg" || name == "GetBlock" {
			require(fn.Recv.List[0].Type, "*BlockChain")
		}
		if name == "reorg" {
			require(fn.Type, "func(oldHead *types.Header, newHead *types.Block) error")
		}
		found = fn.Body.List
	}
	if found == nil {
		panic("review reorganization missing " + name)
	}
	return found
}

// Extract an operator from a specific binary expression. Normalize only
// that token before checking the complete surrounding statements.
func operator(s ast.Node, lhs, rhs string, normal, alternative token.Token) string {
	op := ""
	ast.Inspect(s, func(n ast.Node) bool {
		e, ok := n.(*ast.BinaryExpr)
		if !ok || show(e.X) != lhs || show(e.Y) != rhs {
			return true
		}
		if op != "" || (e.Op != normal && e.Op != alternative) {
			panic("review reorganization guard " + lhs)
		}
		op = e.Op.String()
		e.Op = normal
		return true
	})
	if op == "" {
		panic("review reorganization missing comparison " + lhs)
	}
	return op
}

func main() {
	steps := body(os.Args[1], "reorg", 24)
	longer := operator(steps[4].(*ast.IfStmt).Cond, "oldBlock.NumberU64()", "newBlock.NumberU64()", token.GTR, token.LSS)
	meet := operator(steps[7], "oldBlock.Hash()", "newBlock.Hash()", token.EQL, token.NEQ)
	gap := operator(steps[15], "hash", "(common.Hash{})", token.EQL, token.NEQ)
	// The metrics in statement 8 are outside the transition, and the
	// trailing notifications are checked by the publication projection.
	require(steps[0], `var ( newChain types.Blocks oldChain types.Blocks commonBlock *types.Block deletedTxs
      []common.Hash addedTxs []common.Hash )`)
	require(steps[1], `oldBlock := bc.GetBlock(oldHead.Hash(), oldHead.Number.Uint64())`)
	require(steps[2], `if oldBlock == nil { return errors.New("current head block missing") }`)
	require(steps[3], `newBlock := newHead`)
	require(steps[4], `if oldBlock.NumberU64() > newBlock.NumberU64() { for ; oldBlock != nil &&
      oldBlock.NumberU64() != newBlock.NumberU64(); oldBlock = bc.GetBlock(oldBlock.ParentHash(),
      oldBlock.NumberU64()-1) { oldChain = append(oldChain, oldBlock) for _, tx := range
      oldBlock.Transactions() { deletedTxs = append(deletedTxs, tx.Hash()) } } } else { for ;
      newBlock != nil && newBlock.NumberU64() != oldBlock.NumberU64(); newBlock =
      bc.GetBlock(newBlock.ParentHash(), newBlock.NumberU64()-1) { newChain = append(newChain,
      newBlock) } }`)
	require(steps[5], `if oldBlock == nil { return errInvalidOldChain }`)
	require(steps[6], `if newBlock == nil { return errInvalidNewChain }`)
	require(steps[7], `for { if oldBlock.Hash() == newBlock.Hash() { commonBlock = oldBlock break } oldChain =
      append(oldChain, oldBlock) for _, tx := range oldBlock.Transactions() { deletedTxs =
      append(deletedTxs, tx.Hash()) } newChain = append(newChain, newBlock) oldBlock =
      bc.GetBlock(oldBlock.ParentHash(), oldBlock.NumberU64()-1) if oldBlock == nil { return
      errInvalidOldChain } newBlock = bc.GetBlock(newBlock.ParentHash(), newBlock.NumberU64()-1)
      if newBlock == nil { return errInvalidNewChain } }`)
	require(steps[9], `bc.txLookupCache.Purge()`)
	require(steps[10], `for i := len(newChain) - 1; i >= 1; i-- { bc.writeHeadBlock(newChain[i]) for _, tx := range
      newChain[i].Transactions() { addedTxs = append(addedTxs, tx.Hash()) } }`)
	require(steps[11], `var ( indexesBatch = bc.db.NewBatch() diffs = types.HashDifference(deletedTxs, addedTxs) )`)
	require(steps[12], `for _, tx := range diffs { rawdb.DeleteTxLookupEntry(indexesBatch, tx) }`)
	require(steps[13], `number := commonBlock.NumberU64()`)
	require(steps[14], `if len(newChain) > 1 { number = newChain[1].NumberU64() }`)
	require(steps[15], `for i := number + 1; ; i++ { hash := rawdb.ReadCanonicalHash(bc.db, i) if hash ==
      (common.Hash{}) { break } rawdb.DeleteCanonicalHash(indexesBatch, i) }`)
	require(steps[16], `if err := indexesBatch.Write(); err != nil { log.Crit("Failed to delete useless indexes",
      "err", err) }`)
	require(steps[23], `return nil`)

	diff := body(os.Args[2], "HashDifference", 5)
	require(diff[0], `keep := make([]common.Hash, 0, len(a))`)
	require(diff[1], `remove := make(map[common.Hash]struct{})`)
	require(diff[2], `for _, hash := range b { remove[hash] = struct{}{} }`)
	require(diff[3], `for _, hash := range a { if _, ok := remove[hash]; !ok { keep = append(keep, hash) } }`)
	require(diff[4], `return keep`)

	load := body(os.Args[3], "ReadCanonicalHash", 3)
	require(load[0], `var data []byte`)
	require(load[1], `db.ReadAncients(func(reader ethdb.AncientReaderOp) error { data, _ =
      reader.Ancient(ChainFreezerHashTable, number) if len(data) == 0 { data, _ =
      db.Get(headerHashKey(number)) } return nil })`)
	require(load[2], `return common.BytesToHash(data)`)

	marker := body(os.Args[3], "DeleteCanonicalHash", 1)
	require(marker[0], `if err := db.Delete(headerHashKey(number)); err != nil { log.Crit("Failed to delete number
      to hash mapping", "err", err) }`)

	entry := body(os.Args[4], "DeleteTxLookupEntry", 1)
	require(entry[0], `if err := db.Delete(txLookupKey(hash)); err != nil { log.Crit("Failed to delete transaction
      lookup entry", "err", err) }`)

	read := body(os.Args[5], "GetBlock", 5)
	require(read[0], `if block, ok := bc.blockCache.Get(hash); ok { return block }`)
	require(read[1], `block := rawdb.ReadBlock(bc.db, hash, number)`)
	require(read[2], `if block == nil { return nil }`)
	require(read[3], `bc.blockCache.Add(block.Hash(), block)`)
	require(read[4], `return block`)
	fmt.Printf(`-- Generated from the pinned node's chain and transaction helpers.
import ReorgTypes

namespace Ghost.Reorganization
open HeadPublication

def lower (target : Nat) : List Block → List Block × List Block
  | [] => ([], [])
  | b :: bs =>
    if b.head.number != target then
      let r := lower target bs
      (b :: r.1, r.2)
    else ([], b :: bs)

def align : List Block → List Block → Search
  | [], _ => .stop .old
  | _ :: _, [] => .stop .replacement
  | a :: as, b :: bs =>
    if a.head.hash %s b.head.hash then .ok ⟨a, [], []⟩
    else extend [a] [b] (align as bs)

def walk : List Block → List Block → Search
  | [], _ => .stop .current
  | _ :: _, [] => .stop .replacement
  | a :: as, b :: bs =>
    if a.head.number %s b.head.number then
      let r := lower b.head.number (a :: as)
      extend r.1 [] (align r.2 (b :: bs))
    else
      let r := lower a.head.number (b :: bs)
      extend [] r.1 (align (a :: as) r.2)

-- Cache state for any given transaction immediately after the walk.
def remaining (prior : Option Location) : Search → Option Location
  | .stop _ => prior
  | .ok _ => none

def difference (a b : List Nat) := a.filter fun t => !b.contains t

def deletion (p : Plan) := difference (txs p.dropped) (txs (intermediate p))

-- Finite observations at consecutive slots. The first zero stops the
-- read loop. A later nonzero marker is never reached after this stop.
def prune (height : Nat) : List Nat → List Nat
  | [] => []
  | h :: tail =>
    if h %s 0 then [] else height :: prune ((height + 1) %% (2^64)) tail

def obsolete (p : Plan) (reads : List Nat) := prune ((cutoff p + 1) %% (2^64)) reads

def replay (modes : Block → Index) (s : Store) (bs : List Block) : Store :=
  bs.foldl (fun db b => install db (pending b (modes b))) s

def cleanKeys (p : Plan) (reads : List Nat) :=
  (deletion p).map Key.tx ++ (obsolete p reads).map Key.canonical

def remove (s : Store) (k : Key) : Store := fun x => if x = k then [] else s x

def cleaned (modes : Block → Index) (s : Store) (p : Plan) (reads : List Nat) : Store :=
  (cleanKeys p reads).foldl remove (replay modes s (intermediate p))

def publish (modes : Block → Index) (s : Store) (p : Plan) (reads : List Nat) (tip : Block) : Store :=
  install (cleaned modes s p reads) (pending tip (modes tip))

end Ghost.Reorganization
`, meet, longer, gap)
}
