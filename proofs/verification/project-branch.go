// Check the index for the ordinary reveal paths. Parse the pinned sources
// as data and export per-key decisions. The proof treats the header store,
// successful batch writes and the choice of canonical tip as external.
package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"os"
	"strings"
)

func comparison(s ast.Stmt, a, b string, op token.Token) string {
	matches := 0
	ast.Inspect(s, func(n ast.Node) bool {
		e, ok := n.(*ast.BinaryExpr)
		if ok && text(e.X) == a && text(e.Y) == b && e.Op == op {
			matches++
		}
		return true
	})
	if matches != 1 {
		panic("expected exactly one " + a + " " + op.String() + " " + b)
	}
	switch op {
	case token.LEQ:
		return "≤"
	case token.EQL:
		return "="
	case token.NEQ:
		return "≠"
	default:
		panic("unsupported comparison")
	}
}

// A successful read traverses the loop down to its break, then consults
// at most one canonical header. Guards for missing and moving views are
// checked separately. Count both calls in the final short-circuit guard.
type lookupCost [5]int

func calls(list body) lookupCost {
	var cost lookupCost
	ast.Inspect(&ast.BlockStmt{List: list}, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok {
			switch text(call.Fun) {
			case "chain.GetHeader":
				cost[0]++
			case "chain.GetCanonicalHash":
				cost[1]++
			case "index.RootIndexHead":
				cost[2]++
			case "index.RootFirstHeight":
				cost[3]++
			case "cur.Hash":
				cost[4]++
			}
		}
		return true
	})
	return cost
}

func expressions(elig body) []string {
	loop := elig[8].(*ast.ForStmt).Body.List
	probe := elig[13].(*ast.IfStmt)
	before := calls(loop[:2])
	walk := calls(loop)
	hit := calls(probe.Body.List)
	fixed := calls(append(append(append(body{}, elig[:8]...), elig[9:13]...), elig[14:]...))
	result := make([]string, len(walk))
	for i := range result {
		var terms []string
		if walk[i] != 0 {
			terms = append(terms, fmt.Sprintf("%d * depth", walk[i]))
		}
		if n := before[i] + fixed[i]; n > 0 {
			terms = append(terms, fmt.Sprint(n))
		}
		if hit[i] != 0 {
			terms = append(terms, fmt.Sprintf("%d * extra", hit[i]))
		}
		if len(terms) == 0 {
			panic("missing index access")
		}
		result[i] = strings.Join(terms, " + ")
	}
	return result
}

func projectBranch(dir string, reveal, tree *ast.File, dest string) {
	r := read(dir, "core/ghosttree/roots.go", "4f2d41d84c0d87d0fcde1e96cb1a194171df964d0a2fa8ab7fc330d4d74e16f5")
	chain := read(dir, "core/blockchain.go", "4bc72e1ca822e66aaa32751521d91be3426e6808adc24c0d7f0b81e763e8ebd1")
	db := read(dir, "core/rawdb/accessors_ghosttree.go", "f9e2f9e1251564819fc74aec067e4918dd4c69588ca8b0489646ba7e7c8dd963")
	schema := read(dir, "core/rawdb/schema.go", "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193")
	expect(text(declaration(r, "indexKinds")), "[...]Kind{Coin, Data}")
	elig := function(r, "EligibleRoot")
	move := function(r, "planIndexMove")
	elig.exact(
		`if !kind.valid() { return false, ErrUnknownKind }`,
		`if parent == nil || parent.Number == nil || !parent.Number.IsUint64() { return false, fmt.Errorf("%w: no parent header", ErrRootLookup) }`,
		`index, ok := chain.(RootIndex)`,
		`if !ok { return false, fmt.Errorf("%w: the chain keeps no root index", ErrIndexNotReady) }`,
		`headNumber, headHash, err := index.RootIndexHead()`,
		`if err != nil { return false, err }`,
		`if chain.GetCanonicalHash(headNumber) != headHash { return false, fmt.Errorf("%w: indexed block %d is not canonical", ErrIndexNotReady, headNumber) }`,
		`var ( cur = parent eligible = false forkHash common.Hash )`,
		`for { n := cur.Number.Uint64() if canonical := chain.GetCanonicalHash(n); canonical == cur.Hash() { forkHash = canonical break } if r := HeaderRoot(cur, kind); r != nil && *r == root { eligible = true } if n == 0 { return false, fmt.Errorf("%w: branch of block %x reaches another genesis", ErrRootLookup, parent.Hash()) } next := chain.GetHeader(cur.ParentHash, n-1) if next == nil { return false, fmt.Errorf("%w: header %d %x missing", ErrRootLookup, n-1, cur.ParentHash) } cur = next }`,
		`fork := cur.Number.Uint64()`,
		`if fork > headNumber { return false, fmt.Errorf("%w: indexed up to block %d, needed up to %d", ErrIndexNotReady, headNumber, fork) }`,
		`height, found, err := index.RootFirstHeight(kind, root)`,
		`if err != nil { return false, fmt.Errorf("%w: %v", ErrRootLookup, err) }`,
		`if !eligible && found && height <= fork { h := chain.GetHeader(chain.GetCanonicalHash(height), height) if h == nil { return false, fmt.Errorf("%w: canonical header %d missing", ErrRootLookup, height) } if r := HeaderRoot(h, kind); r == nil || *r != root { return false, fmt.Errorf("%w: index entry at %d does not match the header", ErrRootLookup, height) } eligible = true }`,
		`if n, h, err := index.RootIndexHead(); err != nil || n != headNumber || h != headHash { return false, fmt.Errorf("%w: the index moved during the lookup", ErrIndexNotReady) }`,
		`if chain.GetCanonicalHash(headNumber) != headHash || chain.GetCanonicalHash(fork) != forkHash { return false, fmt.Errorf("%w: the canonical chain moved during the lookup", ErrIndexNotReady) }`,
		`return eligible, nil`,
	)
	function(r, "RootFirstHeight").exact(
		`if !kind.valid() { return 0, false, ErrUnknownKind }`,
		`return rawdb.ReadGhostRootHeight(ix.DB, uint8(kind), root)`,
	)
	function(r, "RootIndexHead").exact(
		`number, hash, ok, err := rawdb.ReadGhostRootIndexHead(ix.DB)`,
		`if err != nil { return 0, common.Hash{}, fmt.Errorf("%w: %v", ErrIndexNotReady, err) }`,
		`if !ok { return 0, common.Hash{}, fmt.Errorf("%w: no index head", ErrIndexNotReady) }`,
		`return number, hash, nil`,
	)
	function(r, "parentOf").exact(
		`n := h.Number.Uint64()`,
		`if n == 0 { return nil, fmt.Errorf("%w: genesis reached", errStaleIndex) }`,
		`parent := chain.GetHeader(h.ParentHash, n-1)`,
		`if parent == nil { return nil, fmt.Errorf("%w: header %d %x missing", errStaleIndex, n-1, h.ParentHash) }`,
		`return parent, nil`,
	)
	move.exact(
		`number, hash, ok, err := rawdb.ReadGhostRootIndexHead(db)`,
		`if err != nil { return nil, err }`,
		`if !ok { return nil, fmt.Errorf("%w: no index head", errStaleIndex) }`,
		`old := chain.GetHeader(hash, number)`,
		`if old == nil { return nil, fmt.Errorf("%w: indexed head %d %x missing", errStaleIndex, number, hash) }`,
		`move := &indexMove{deletes: make(map[rootKey]bool), writes: make(map[rootKey]uint64)}`,
		`added := make(map[rootKey]uint64)`,
		`disconnect := func(h *types.Header) error { n := h.Number.Uint64() for _, kind := range indexKinds { r := HeaderRoot(h, kind) if r == nil { continue } stored, found, err := rawdb.ReadGhostRootHeight(db, uint8(kind), *r) if err != nil { return err } if !found || stored > n { return fmt.Errorf("%w: no entry of the %v root of block %d", errStaleIndex, kind, n) } if stored == n { move.deletes[rootKey{kind, *r}] = true } } return nil }`,
		`connect := func(h *types.Header) { for _, kind := range indexKinds { if r := HeaderRoot(h, kind); r != nil { added[rootKey{kind, *r}] = h.Number.Uint64() } } }`,
		`cur := head`,
		`for old.Number.Uint64() > cur.Number.Uint64() { if err := disconnect(old); err != nil { return nil, err } if old, err = parentOf(chain, old); err != nil { return nil, err } }`,
		`for cur.Number.Uint64() > old.Number.Uint64() { connect(cur) if cur, err = parentOf(chain, cur); err != nil { return nil, err } }`,
		`for old != cur && old.Hash() != cur.Hash() { if err := disconnect(old); err != nil { return nil, err } connect(cur) if old, err = parentOf(chain, old); err != nil { return nil, err } if cur, err = parentOf(chain, cur); err != nil { return nil, err } }`,
		`fork := cur.Number.Uint64()`,
		`for k, n := range added { if !move.deletes[k] { stored, found, err := rawdb.ReadGhostRootHeight(db, uint8(k.kind), k.root) if err != nil { return nil, err } if found && stored <= fork { continue } if found { return nil, fmt.Errorf("%w: entry of a %v root at %d above the fork point %d", errStaleIndex, k.kind, stored, fork) } } delete(move.deletes, k) move.writes[k] = n }`,
		`return move, nil`,
	)
	function(r, "planIndexRebuild").exact(
		`move := &indexMove{clear: true, writes: make(map[rootKey]uint64)}`,
		`for cur := head; ; { for _, kind := range indexKinds { if r := HeaderRoot(cur, kind); r != nil { move.writes[rootKey{kind, *r}] = cur.Number.Uint64() } } if cur.Number.Uint64() == 0 { return move, nil } parent := chain.GetHeader(cur.ParentHash, cur.Number.Uint64()-1) if parent == nil { return nil, fmt.Errorf("%w: header %d %x missing", ErrRootLookup, cur.Number.Uint64()-1, cur.ParentHash) } cur = parent }`,
	)
	function(r, "MoveRootIndex").exact(
		`if head == nil || head.Number == nil || !head.Number.IsUint64() { return fmt.Errorf("%w: no head header", ErrRootLookup) }`,
		`move, err := planIndexMove(db, chain, head)`,
		`if errors.Is(err, errStaleIndex) { move, err = planIndexRebuild(chain, head) }`,
		`if err != nil { return err }`,
		`if move.clear { err := rawdb.IterateGhostRootHeights(db, func(kind uint8, root common.Hash, _ uint64) error { return rawdb.DeleteGhostRootHeight(w, kind, root) }) if err != nil { return err } }`,
		`for k := range move.deletes { if err := rawdb.DeleteGhostRootHeight(w, uint8(k.kind), k.root); err != nil { return err } }`,
		`for k, number := range move.writes { if err := rawdb.WriteGhostRootHeight(w, uint8(k.kind), k.root, number); err != nil { return err } }`,
		`return rawdb.WriteGhostRootIndexHead(w, head.Number.Uint64(), head.Hash())`,
	)
	function(tree, "HeaderRoot").exact(
		`if header == nil { return nil }`,
		`switch kind { case Coin: return header.CoinTreeRoot case Data: return header.DataTreeRoot }`,
		`return nil`,
	)
	function(reveal, "rootEligible").exact(
		`parent := env.parent(env.Header)`,
		`if parent == nil { return false }`,
		`if chain, ok := env.Chain.(ghosttree.HeaderLookup); ok { eligible, err := ghosttree.EligibleRoot(chain, parent, kind, root) if !errors.Is(err, ghosttree.ErrIndexNotReady) { return err == nil && eligible } }`,
		`for h := parent; h != nil; h = env.parent(h) { if r := ghosttree.HeaderRoot(h, kind); r != nil && *r == root { return true } }`,
		`return false`,
	)
	function(db, "ReadGhostRootIndexHead").exact(
		`data, err := readOptional(db, ghostRootIndexHeadKey)`,
		`if err != nil || data == nil { return 0, common.Hash{}, false, err }`,
		`if len(data) != 8+common.HashLength { return 0, common.Hash{}, false, fmt.Errorf("root index head of %d bytes", len(data)) }`,
		`return binary.BigEndian.Uint64(data), common.BytesToHash(data[8:]), true, nil`,
	)
	function(db, "WriteGhostRootIndexHead").exact(
		`data := make([]byte, 8+common.HashLength)`,
		`binary.BigEndian.PutUint64(data, number)`,
		`copy(data[8:], hash[:])`,
		`return db.Put(ghostRootIndexHeadKey, data)`,
	)
	function(db, "DeleteGhostRootIndexHead").exact(
		`return db.Delete(ghostRootIndexHeadKey)`,
	)
	function(db, "ReadGhostRootHeight").exact(
		`data, err := readOptional(db, ghostRootIndexKey(kind, root))`,
		`if err != nil || data == nil { return 0, false, err }`,
		`if len(data) != 8 { return 0, false, fmt.Errorf("root index entry of %d bytes", len(data)) }`,
		`return binary.BigEndian.Uint64(data), true, nil`,
	)
	function(db, "WriteGhostRootHeight").exact(
		`return db.Put(ghostRootIndexKey(kind, root), encodeBlockNumber(number))`,
	)
	function(schema, "ghostRootIndexKey").exact(
		`key := make([]byte, len(ghostRootIndexPrefix)+1+common.HashLength)`,
		`copy(key, ghostRootIndexPrefix)`,
		`key[len(ghostRootIndexPrefix)] = kind`,
		`copy(key[len(ghostRootIndexPrefix)+1:], root[:])`,
		`return key`,
	)
	function(chain, "writeHeadBlock").contains(
		`batch := bc.db.NewBatch()`,
		`rawdb.WriteHeadHeaderHash(batch, block.Hash())`,
		`rawdb.WriteHeadFastBlockHash(batch, block.Hash())`,
		`rawdb.WriteCanonicalHash(batch, block.Hash(), block.NumberU64())`,
		`rawdb.WriteTxLookupEntriesByBlock(batch, block)`,
		`rawdb.WriteHeadBlockHash(batch, block.Hash())`,
		`bc.moveRootIndex(batch, block.Header())`,
		`if err := batch.Write(); err != nil { log.Crit("Failed to update chain indexes and markers", "err", err) }`,
	)
	function(chain, "moveRootIndex").exact(
		`if err := ghosttree.MoveRootIndex(bc.db, bc, batch, head); err != nil { log.Error("Tree-root index not updated", "number", head.Number, "hash", head.Hash(), "err", err) if err := rawdb.DeleteGhostRootIndexHead(batch); err != nil { log.Crit("Failed to mark the tree-root index not ready", "err", err) } }`,
	)
	cost := expressions(elig)
	boundary := elig[8].(*ast.ForStmt).Body.List[1].(*ast.IfStmt)
	saved := boundary.Body.List[0].(*ast.AssignStmt)
	expect(text(saved.Lhs[0]), "forkHash")
	guard := move[12].(*ast.ForStmt).Cond.(*ast.BinaryExpr)
	if guard.Op != token.LAND {
		panic("expected short-circuit fork comparison")
	}
	result := strings.NewReplacer(
		"@LE@", comparison(elig[13], "height", "fork", token.LEQ),
		"@EQ@", comparison(move[7], "stored", "n", token.EQL),
		"@KEEP@", comparison(move[14], "stored", "fork", token.LEQ),
		"@BOUNDARY@", comparison(boundary, "canonical", "cur.Hash()", token.EQL),
		"@OBSERVATION@", text(saved.Rhs[0]), "@DIGESTS@", cost[4],
		"@REF@", comparison(move[12], "old", "cur", token.NEQ),
		"@DIFFERENT@", comparison(move[12], "old.Hash()", "cur.Hash()", token.NEQ),
		"@HEADERS@", cost[0], "@CANONICAL@", cost[1], "@HEADS@", cost[2], "@HEIGHTS@", cost[3],
	).Replace(`-- Projected decision points and lookup costs of the pinned node.
namespace Ghost.Root

-- Project one (kind, root) pair at a time. The height comparison
-- includes the common ancestor. The candidate block is excluded.
def probe (side : Bool) (first : Option Nat) (fork : Nat) : Bool :=
  !side && first.any (fun n => decide (n @LE@ fork))

inductive Answer where
  | accept
  | absent
  | unavailable
  | fault
  deriving DecidableEq

def lookup (side : Bool) (first : Option Nat) (fork : Nat)
    (ready readOK headerOK stable : Bool) : Answer :=
  if !ready then .unavailable
  else if !readOK then .fault
  else if probe side first fork && !headerOK then .fault
  else if !stable then .unavailable
  else if side || probe side first fork then .accept else .absent

-- A call to the full node may use the parent walk on an unavailable
-- index. A bad entry or unreadable header is a separate result.
def nodeDecision (walk : Bool) : Answer → Bool
  | .accept => true
  | .unavailable => walk
  | _ => false

def removeAt (prior : Option Nat) (height : Nat) : Bool :=
  prior.any (fun n => decide (n @EQ@ height))

-- none means the projection detected an inconsistent prior entry.
-- some none is a successful change that leaves no first height.
def patch (fork : Nat) (prior : Option Nat) (removed : Bool) (added : Option Nat) :
    Option (Option Nat) :=
  match added with
  | none => some (if removed then none else prior)
  | some n =>
    if !removed then
      match prior with
      | some stored => if stored @KEEP@ fork then some prior else none
      | none => some (some n)
    else some (some n)

structure Reads where
  headers : Nat
  canonical : Nat
  heads : Nat
  heights : Nat
  deriving DecidableEq

-- Counts for the successful read path after receiving the parent.
def reads (depth : Nat) (fetch : Bool) : Reads :=
  let extra := if fetch then 1 else 0
  ⟨@HEADERS@, @CANONICAL@, @HEADS@, @HEIGHTS@⟩

-- These labels stand for header references and digest observations.
-- The walk stops at the first match and keeps its canonical value.
def atBoundary (canonical observed : Nat) : Bool := decide (canonical @BOUNDARY@ observed)
def saveFork (canonical : Nat) := @OBSERVATION@
def walkHashes (depth : Nat) : Nat := @DIGESTS@

-- The right side is only evaluated for distinct references.
def needsHashes (old cur : Nat) : Bool := decide (old @REF@ cur)
def separateParents (old cur left right : Nat) : Bool :=
  needsHashes old cur && decide (left @DIFFERENT@ right)

end Ghost.Root
`)
	if err := os.WriteFile(dest, []byte(result), 0600); err != nil {
		panic(err)
	}
}
