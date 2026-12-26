// Project the count predicates and the read mask from the node. The
// structural matches cover the loops which the frontier lemmas model.
package main

import (
	"fmt"
	"go/ast"
	"os"
)

func projectFrontier(tree *ast.File, path string) {
	function(tree, "node").exact(
		`return K(nodeTag(kind), []byte{byte(level)}, left[:], right[:])`,
	)
	function(tree, "zeros").exact(
		`z := make([]common.Hash, depth+1)`,
		`z[0] = EmptyLeaf`,
		`for l := 0; l < depth; l++ { z[l+1] = node(kind, l, z[l], z[l]) }`,
		`return z`,
	)
	function(tree, "store").exact(
		`addr := TreeAccount(kind)`,
		`ensureAccount(st, addr)`,
		`set := func(slot uint64, before, after common.Hash) { if before != after { st.SetState(addr, Slot(slot), after) } }`,
		`set(SlotTreeIndex, word(old.index), word(s.index))`,
		`set(SlotLeafCount, word(old.count), word(s.count))`,
		`set(SlotLastFilled, word(old.lastFilled), word(s.lastFilled))`,
		`set(SlotFinalRoot, old.finalRoot, s.finalRoot)`,
		`for l := 0; l < p.Depth; l++ { set(uint64(SlotFrontier+l), old.frontier[l], s.frontier[l]) }`,
	)
	function(tree, "nextGlobal").exact(
		`s, err := load(p, st, kind)`,
		`if err != nil { return 0, err }`,
		`index, pos := s.index, s.count`,
		`if s.count == p.capacity() { switch { case s.lastFilled == height: return 0, ErrFillingBlock case s.index == math.MaxUint64: return 0, ErrIndexExhausted } index, pos = s.index+1, 0 }`,
		`return GlobalPosition(index, uint32(pos))`,
	)
	function(tree, "appendLeaf").exact(
		`if err := p.usable(); err != nil { return AppendResult{}, err }`,
		`if !kind.valid() { return AppendResult{}, ErrUnknownKind }`,
		`if leaf == (common.Hash{}) { return AppendResult{}, ErrZeroLeaf }`,
		`old, err := load(p, st, kind)`,
		`if err != nil { return AppendResult{}, err }`,
		`s := *old`,
		`if s.count == p.capacity() { switch { case s.lastFilled == height: return AppendResult{}, ErrFillingBlock case s.index == math.MaxUint64: return AppendResult{}, ErrIndexExhausted } s.index++ s.count = 0 s.finalRoot = common.Hash{} s.frontier = [MaxDepth]common.Hash{} }`,
		`position := s.count`,
		`cur := leaf`,
		`for l := 0; l < p.Depth; l++ { if position>>l&1 == 0 { s.frontier[l] = cur break } cur = node(kind, l, s.frontier[l], cur) }`,
		`s.count++`,
		`if s.count == p.capacity() { s.lastFilled = height s.finalRoot = cur }`,
		`store(p, st, kind, old, &s)`,
		`return AppendResult{Kind: kind, TreeIndex: s.index, Position: uint32(position), Leaf: leaf}, nil`,
	)
	function(tree, "root").exact(
		`if err := p.usable(); err != nil { return common.Hash{}, err }`,
		`if !kind.valid() { return common.Hash{}, ErrUnknownKind }`,
		`s, err := load(p, st, kind)`,
		`if err != nil { return common.Hash{}, err }`,
		`return s.frontierRoot(p, kind), nil`,
	)
	if text(declaration(tree, "releaseZeros")) != "[2][]common.Hash{zeros(Coin, Release.Depth), zeros(Data, Release.Depth)}" {
		panic("wrong empty-root table")
	}
	method(tree, "Params", "zeros").exact(
		`if p.Depth == Release.Depth { return releaseZeros[kind] }`,
		`return zeros(kind, p.Depth)`,
	)
	fold := method(tree, "*treeState", "frontierRoot")
	width := capture(fold[2], `start := min\(p\.Depth, bits\.TrailingZeros(64)\(s\.count\)\)`)
	fold.exact(
		`if s.count == p.capacity() { return s.finalRoot }`,
		`z := p.zeros(kind)`,
		"start := min(p.Depth, bits.TrailingZeros"+width+"(s.count))",
		`cur := z[start]`,
		`for l := start; l < p.Depth; l++ { if s.count>>l&1 == 1 { cur = node(kind, l, s.frontier[l], cur) } else { cur = node(kind, l, cur, z[l]) } }`,
		`return cur`,
	)

	load := function(tree, "load")
	combine := capture(load[6], `needed := s\.count ([|&]) \(s\.count \+ 1\)`)
	useMask := "needed := s.count " + combine + " (s.count + 1)"
	function(tree, "load").exact(
		`addr := TreeAccount(kind)`,
		`var ( s treeState ok bool )`,
		`if s.index, ok = readUint(st.GetState(addr, Slot(SlotTreeIndex))); !ok { return nil, fmt.Errorf("%w: %v tree index out of range", ErrCorruptTreeState, kind) }`,
		`if s.count, ok = readUint(st.GetState(addr, Slot(SlotLeafCount))); !ok || s.count > p.capacity() { return nil, fmt.Errorf("%w: %v leaf count above %d", ErrCorruptTreeState, kind, p.capacity()) }`,
		`if s.lastFilled, ok = readUint(st.GetState(addr, Slot(SlotLastFilled))); !ok { return nil, fmt.Errorf("%w: %v last filled height out of range", ErrCorruptTreeState, kind) }`,
		`s.finalRoot = st.GetState(addr, Slot(SlotFinalRoot))`,
		useMask,
		`for l := 0; l < p.Depth; l++ { if s.count == p.capacity() || needed>>l&1 == 1 { s.frontier[l] = st.GetState(addr, Slot(uint64(SlotFrontier+l))) } }`,
		`if s.count == p.capacity() { if s.finalRoot == (common.Hash{}) { return nil, fmt.Errorf("%w: %v tree full without a final root", ErrCorruptTreeState, kind) } return &s, nil }`,
		`if s.finalRoot != (common.Hash{}) { return nil, fmt.Errorf("%w: %v tree not full but has a final root", ErrCorruptTreeState, kind) }`,
		`for l := 0; l < p.Depth; l++ { if s.count>>l&1 == 1 && s.frontier[l] == (common.Hash{}) { return nil, fmt.Errorf("%w: %v frontier slot %d empty under a set bit", ErrCorruptTreeState, kind, l) } }`,
		`return &s, nil`,
	)

	op := map[string]string{"|": "|||", "&": "&&&"}[combine]
	model := fmt.Sprintf(`-- Projected from the selected node's tree reader.
namespace Ghost.Opening.Frontier

def selected (h n i : Nat) :=
  decide (n = 2^h ∨ (((n %s (n+1)) >>> i) &&& 1) = 1)

-- The bit width is fixed by the Go trailing-zero operation. A zero
-- word scans to the limit. Depth is clamped before indexing the table.
def clearRun (n i : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => if ((n >>> i) &&& 1) = 0 then clearRun n (i+1) w + 1 else 0

def firstLevel (h n : Nat) := min h (clearRun n 0 %s)

end Ghost.Opening.Frontier
`, op, width)
	if err := os.WriteFile(path, []byte(model), 0600); err != nil {
		panic(err)
	}
}

// The restore path computes the same carry and root as the state tree,
// retaining a page digest as a side result. Check the exact loop bodies.
func projectRestore(file *ast.File) {
	function(file, "restoreAppend").exact(
		"cur := leaf",
		"for l := 0; l < p.Depth; l++ { if s.count>>l&1 == 0 { s.frontier[l] = cur break } cur = node(kind, l, s.frontier[l], cur) if l+1 == PageLevels { page = cur } }",
		"s.count++",
		"if s.count == p.capacity() { s.finalRoot = cur }",
		"return page",
	)
	init := function(file, "NewRestoreTail")
	loop := init[len(init)-2].(*ast.RangeStmt)
	body(loop.Body.List).contains(
		"s.index, s.count = e.Index, e.Count",
		"if s.count > 0 { if len(e.Siblings) != h.p.Depth { return nil, fmt.Errorf(\"%w: %v snapshot path has %d siblings\", ErrCorruptHistory, k, len(e.Siblings)) } s.count-- z := h.p.zeros(k) for l, sibling := range e.Siblings { if s.count>>l&1 == 0 && sibling != z[l] { return nil, fmt.Errorf(\"%w: %v snapshot path extends past the final leaf\", ErrRootMismatch, k) } } copy(s.frontier[:], e.Siblings) s.restoreAppend(h.p, k, e.Leaf) }",
		"want := HeaderRoot(header, k)",
		"if want == nil || s.frontierRoot(h.p, k) != *want { return nil, fmt.Errorf(\"%w: %v snapshot at block %d\", ErrRootMismatch, k, n) }",
	)
}
