// Project the checked restore paths and prepare a test-only copy of the
// actual page loop whose history receiver records the requests.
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
	"strings"

	"golang.org/x/tools/go/packages"
)

const module = "github.com/ethereum/go-ethereum/"

func require(ok bool, why string) {
	if !ok {
		panic("review snapshot page projection: " + why)
	}
}

func show(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return buf.String()
}

func compact(s string) string { return strings.Join(strings.Fields(s), "") }

// Match in execution order. The source pins independently bind the rest
// of each file, including all error returns.
func ordered(f *ast.FuncDecl, pieces ...string) {
	s := compact(show(f.Body))
	for _, part := range pieces {
		var ok bool
		_, s, ok = strings.Cut(s, compact(part))
		require(ok, f.Name.Name+" missing or reordered "+part)
	}
}

func function(pkg *packages.Package, filename, name, receiver string) *ast.FuncDecl {
	for _, file := range pkg.Syntax {
		if filepath.Base(pkg.Fset.Position(file.Pos()).Filename) != filename {
			continue
		}
		for _, decl := range file.Decls {
			f, ok := decl.(*ast.FuncDecl)
			if !ok || f.Name.Name != name {
				continue
			}
			sig := pkg.TypesInfo.Defs[f.Name].Type().(*types.Signature)
			if receiver == "" {
				require(sig.Recv() == nil, name)
			} else {
				require(sig.Recv() != nil && sig.Recv().Type().String() == receiver, name)
			}
			ast.Inspect(f.Body, func(n ast.Node) bool {
				switch e := n.(type) {
				case *ast.IfStmt:
					typ := pkg.TypesInfo.TypeOf(e.Cond).Underlying().(*types.Basic)
					require(typ.Info()&types.IsBoolean != 0, show(e.Cond))
				case *ast.SelectorExpr:
					obj := pkg.TypesInfo.Uses[e.Sel]
					require(obj != nil, show(e))
					if sel := pkg.TypesInfo.Selections[e]; sel != nil {
						require(sel.Obj() == obj, show(e))
					} else if id, ok := e.X.(*ast.Ident); ok {
						if path := map[string]string{"ghosttree": "core/ghosttree", "rawdb": "core/rawdb", "common": "common"}[id.Name]; path != "" {
							require(obj.Pkg().Path() == module+path, show(e))
						}
					}
				}
				return true
			})
			return f
		}
	}
	panic("missing " + name)
}

func value(v constant.Value) uint64 {
	n, ok := constant.Uint64Val(constant.ToInt(v))
	require(ok, "integer constant")
	return n
}

func number(p *packages.Package, name string) uint64 {
	return value(p.Types.Scope().Lookup(name).(*types.Const).Val())
}

func checkLoop(f *ast.FuncDecl) {
	ordered(f, "roots, err := h.PageRoots(kind, index, anchor)",
		"if err != nil { return nil, err }", "n := len(roots)",
		"pages: make([][]ghosttree.PageEntry, n)",
		"for start := 0; start < n; {",
		"size := min(ghosttree.PageSetPages, n-start)",
		"if start > 0 && size < ghosttree.PageSetPages {",
		"size = 1", "page, err := h.Page(kind, index, uint32(start), anchor)",
		"if err != nil { return nil, err }", "set = []*ghosttree.TreePage{page}",
		"else { want := make([]uint32, size)",
		"for i := range want { want[i] = uint32(start + i) }",
		"set, err = h.PageSet(kind, index, want, anchor)",
		"if err != nil { return nil, err }",
		"if len(set) != size", "for i, page := range set { p := start + i",
		"if page.Page != uint32(p) || page.Kind != kind || page.TreeIndex != index || int(page.Filled) != len(page.Entries)",
		"tr.pages[p] = page.Entries", "tr.count += uint64(len(page.Entries))",
		"start += size", "return tr, nil")
}

func checkWitnesses(f *ast.FuncDecl) {
	ordered(f,
		"if uint64(len(pages)) > (uint64(1)<<m.depth)/ghosttree.PageLeaves",
		"count := 0", "for p, leaves := range pages",
		"if len(leaves) == 0 || len(leaves) > ghosttree.PageLeaves || (p < len(pages)-1 && len(leaves) != ghosttree.PageLeaves)",
		"lower[p] = m.levels(0, ghosttree.PageLevels, leaves)",
		"count += len(leaves)", "if roots == nil", "roots[p] = m.top(0, lower[p])",
		"if len(roots) != len(pages)",
		"upper := m.levels(ghosttree.PageLevels, m.depth-ghosttree.PageLevels, roots)",
		"root := m.top(ghosttree.PageLevels, upper)",
		"size := m.depth * common.HashLength", "if withLeaf { size += common.HashLength }",
		"if count == 0 { return nil, root, nil }",
		"out := make([][]byte, 0, count)",
		"suffix := make([]byte, 0, (m.depth-ghosttree.PageLevels)*common.HashLength)",
		"for p, leaves := range pages", "if m.top(0, lower[p]) != roots[p]",
		"suffix = suffix[:0]",
		"for k := 0; k < m.depth-ghosttree.PageLevels; k++ { s := m.sibling(ghosttree.PageLevels, upper, k, uint64(p)>>k) suffix = append(suffix, s[:]...) }",
		"slab := make([]byte, len(leaves)*size)", "for off, leaf := range leaves",
		"rec := slab[off*size : off*size : (off+1)*size]",
		"if withLeaf { rec = append(rec, leaf[:]...) }",
		"for k := 0; k < ghosttree.PageLevels; k++ { s := m.sibling(0, lower[p], k, uint64(off)>>k) rec = append(rec, s[:]...) }",
		"rec = append(rec, suffix...)", "out = append(out, rec)", "return out, root, nil")
}

func checkHints(f *ast.FuncDecl) {
	ordered(f, "for _, set := range dbs.Notes",
		"roots, err := h.PageRoots(set.Kind, set.TreeIndex, dbs.Anchor)",
		"if err != nil { return nil, err }",
		"if ghosttree.RootFromPageRoots(set.Kind, roots) != set.Root { return nil, fmt.Errorf(",
		"tags := make([][ghosttree.TagBytes]byte, len(set.Records))",
		"for i, note := range set.Records { copy(tags[i][:], note[common.HashLength:]) }",
		"t, err := NewHintTable(set.Kind, set.TreeIndex, tags)",
		"if err != nil { return nil, err }", "out = append(out, t)", "return out, nil")
}

// All controls change only an in-memory copy of an already typed syntax
// tree. They must fail the structural check even after file pins pass.
func reject(f *ast.FuncDecl, match func(*ast.FuncDecl), expression string, change token.Token) {
	var target *ast.BinaryExpr
	ast.Inspect(f.Body, func(n ast.Node) bool {
		if b, ok := n.(*ast.BinaryExpr); ok && compact(show(b)) == compact(expression) {
			require(target == nil, "ambiguous control")
			target = b
		}
		return true
	})
	require(target != nil && target.Op != change, expression)
	saved := target.Op
	defer func() {
		target.Op = saved
		detail := fmt.Sprint(recover())
		require(strings.HasPrefix(detail, "review snapshot page projection: "+f.Name.Name+" missing or reordered "), "accepted control "+expression)
	}()
	target.Op = change
	match(f)
}

func traceCopy(f *ast.FuncDecl, target string) {
	sig := "func readTree(h *ghosttree.History,"
	decl := show(f)
	require(strings.HasPrefix(decl, sig), "page loop signature")
	decl = "func tracedReadTree(h *pageRecorder," + strings.TrimPrefix(decl, sig)
	src := `package ghostpir

import (
    "fmt"
    "github.com/ethereum/go-ethereum/common"
    "github.com/ethereum/go-ethereum/core/ghosttree"
)

` + decl
	if err := os.WriteFile(target, []byte(src), 0600); err != nil {
		panic(err)
	}
}

func checkHistory(tree *packages.Package) {
	history := func(name string) *ast.FuncDecl {
		return function(tree, "serve.go", name, "*"+module+"core/ghosttree.History")
	}
	ordered(history("PageSet"), "if len(pages) == 0 || len(pages) > PageSetPages",
		"if uint64(p) >= h.p.pagesPerTree() || (i > 0 && p <= pages[i-1])",
		"v, err := h.view(kind, treeIndex, anchor)", "if count == 0", "if count <= PageSetPages",
		"if uint64(len(pages)) != count || pages[0] != 0 || uint64(pages[len(pages)-1]) != count-1",
		"else if len(pages) != PageSetPages || uint64(pages[len(pages)-1]) >= count",
		"for _, p := range pages", "page, err := h.readPage(kind, treeIndex, p, v)", "out = append(out, page)")
	ordered(history("Page"), "if uint64(page) >= h.p.pagesPerTree()",
		"v, err := h.view(kind, treeIndex, anchor)", "if err != nil { return nil, err }",
		"return h.readPage(kind, treeIndex, page, v)")
	ordered(history("view"), "number, header, err := h.canonicalHeader(anchor)",
		"if err != nil", "return nil, err", "if cached := h.cachedView(key); cached != nil",
		"roots, err := h.pageRoots(kind, treeIndex, count)",
		"if got := rootFromPageRoots(h.p, kind, roots); got != *want",
		"h.storeView(key, v)")
	ordered(history("PageRoots"), "v, err := h.view(kind, treeIndex, anchor)",
		"if err != nil { return nil, err }", "return slices.Clone(v.roots), nil")
	ordered(history("readPage"), "if uint64(page) >= uint64(len(v.roots))",
		"first := uint64(page) * PageLeaves", "end := min(v.count, first+PageLeaves)",
		"out.Entries = make([]PageEntry, 0, end-first)", "for pos := first; pos < end; pos++",
		"rec, err := h.mustRead(slot{kind, treeIndex, uint32(pos)})",
		"out.Entries = append(out.Entries, PageEntry{Leaf: rec.leaf, Note: rec.note, Salt: rec.salt})",
		"leaves = append(leaves, rec.leaf)", "if PageRoot(kind, leaves) != v.roots[page]",
		"out.Filled = uint32(len(out.Entries))")
	ordered(history("MarkerPage"), "number, _, err := h.canonicalHeader(anchor)",
		"if err := h.covers(anchor, number); err != nil", "count, err := h.countAt(kind, index, number)",
		"first := uint64(page) * PageLeaves", "if first >= count { return out, nil }",
		"end := min(count, first+PageLeaves)", "out.Markers = make([]common.Hash, 0, end-first)",
		"for pos := first; pos < end; pos++", "rec, err := h.mustRead(slot{kind, index, uint32(pos)})",
		"out.Markers = append(out.Markers, rec.leaf)")
	ordered(history("mustRead"), "enc, err := h.encoded(s)", "if err != nil", "if enc == nil",
		"return storedValue(enc)")
	ordered(function(tree, "history.go", "storedValue", ""),
		"if len(enc) != storedSize && len(enc) != storedSaltedSize",
		"number: binary.BigEndian.Uint64(enc)", "copy(s.leaf[:], enc[8:])",
		"copy(s.note[:], enc[8+common.HashLength:storedSize])", "if len(enc) == storedSaltedSize",
		"s.salt = new([SaltBytes]byte)", "copy(s.salt[:], enc[storedSize:])", "return s, nil")
}

func main() {
	cfg := packages.Config{
		Mode: packages.LoadSyntax, BuildFlags: []string{"-mod=readonly"},
		ParseFile: func(fs *token.FileSet, path string, src []byte) (*ast.File, error) {
			return parser.ParseFile(fs, path, src, parser.SkipObjectResolution)
		},
	}
	pkgs, err := packages.Load(&cfg, "./core/ghostpir", "./core/ghosttree", "./common")
	require(err == nil && len(pkgs) == 3 && packages.PrintErrors(pkgs) == 0, fmt.Sprint(err))
	byPath := map[string]*packages.Package{}
	for _, pkg := range pkgs {
		byPath[pkg.PkgPath] = pkg
	}
	pir, tree, common := byPath[module+"core/ghostpir"], byPath[module+"core/ghosttree"], byPath[module+"common"]
	require(tree != nil && pir != nil && common != nil, "node packages")
	checkHistory(tree)
	loop := function(pir, "databases.go", "readTree", "")
	checkLoop(loop)
	next := loop.Body.List[4].(*ast.ForStmt)
	require(pir.TypesInfo.TypeOf(next.Cond.(*ast.BinaryExpr).X) == types.Typ[types.Int], "page cursor")
	single := next.Body.List[2].(*ast.IfStmt)
	call := single.Body.List[1].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr)
	require(pir.TypesInfo.TypeOf(call.Args[2]) == types.Typ[types.Uint32], "single page width")
	witness := function(pir, "databases.go", "witnessRecords", module+"core/ghostpir.merkle")
	checkWitnesses(witness)
	hints := function(pir, "snapshot.go", "snapshotHints", "")
	checkHints(hints)
	reject(loop, checkLoop, "size < ghosttree.PageSetPages", token.LEQ)
	reject(loop, checkLoop, "page.Page != uint32(p)", token.EQL)
	reject(witness, checkWitnesses, "uint64(p)>>k", token.SHL)
	reject(hints, checkHints, "ghosttree.RootFromPageRoots(set.Kind, roots) != set.Root", token.EQL)
	traceCopy(loop, os.Args[1])

	ordered(function(pir, "snapshot.go", "buildSnapshotAt", ""),
		"dbs, err := BuildDatabases(h, hash)", "if err != nil { return nil, err }",
		"hints, err := snapshotHints(h, dbs)", "if err != nil { return nil, err }",
		"if last == nil || last.Root != want", "snap := &Snapshot{Databases: dbs, Hints: hints}",
		"for _, t := range hints", "t.BucketRecords()", "t.OverflowRecords()")
	ordered(function(pir, "databases.go", "BuildDatabases", ""),
		"depth := ghosttree.Release.Depth", "for _, kind := range []ghosttree.Kind{ghosttree.Coin, ghosttree.Data}",
		"trees, err := readTrees(h, kind, anchor)", "leaves[p][i] = page[i].Leaf",
		"withLeaf := kind == ghosttree.Data", "recs, root, err := m.witnessRecords(leaves, tr.roots, withLeaf)",
		"if want := ghosttree.RootFromPageRoots(kind, tr.roots); root != want",
		"Records: noteRecords(tr)", "recs, root, err := m.witnessRecords(pages, nil, true)")
	ordered(function(pir, "databases.go", "noteRecords", ""),
		"slab := make([]byte, int(tr.count)*NoteRecordSize)",
		"for _, page := range tr.pages", "for i := range page",
		"rec := slab[:NoteRecordSize:NoteRecordSize]", "slab = slab[NoteRecordSize:]",
		"copy(rec, page[i].Leaf[:])", "copy(rec[common.HashLength:], page[i].Note[:])",
		"if salt := page[i].Salt; salt != nil", "rec[common.HashLength+ghosttree.NoteBytes] = 1",
		"copy(rec[common.HashLength+ghosttree.NoteBytes+1:], salt[:])", "out = append(out, rec)")
	ordered(function(pir, "tables.go", "BuildHintTables", ""),
		"trees, err := readTrees(h, kind, anchor)", "for _, page := range tr.pages",
		"copy(tag[:], page[i].Note[:ghosttree.TagBytes])", "tags = append(tags, tag)",
		"t, err := NewHintTable(kind, tr.index, tags)")
	table := function(pir, "tables.go", "NewHintTable", "")
	ordered(table, "count := uint64(len(tags))", "if count > uint64(1)<<32",
		"for pos, tag := range tags", "k := HintBucketOf(count, tag)",
		"e := HintEntry{Tag: tag, Position: uint32(pos)}", "if len(b.Slots) < HintSlots",
		"b.Slots = append(b.Slots, e)", "spill[k] = append(spill[k], e)",
		"t.Buckets[k].Overflow = uint64(len(t.Overflow))", "t.Overflow = append(t.Overflow, spill[k]...)")
	maxCount := table.Body.List[1].(*ast.IfStmt).Cond.(*ast.BinaryExpr).Y
	fmt.Printf(`-- Generated by project.go from the selected node's typed restore builder.
import PageTypes

namespace Ghost.SnapshotPages

def width : Nat := %d
def pageLeaves : Nat := %d
def pageLevels : Nat := %d
def depth : Nat := %d
def hashBytes : Nat := %d
def tagBytes : Nat := %d
def noteBytes : Nat := %d
def saltBytes : Nat := %d
def storedSize : Nat := %d
def saltedSize : Nat := %d
def noteSize : Nat := %d
def hintSlots : Nat := %d
def maxNotes : Nat := %d

def request (start left : Nat) : Request :=
  let size := min width left
  if 0 < start ∧ size < width then ⟨.single, start, 1⟩
  else ⟨.pageSet, start, size⟩

def pageOK (kind tree start i : Nat) (reply : Reply) : Bool :=
  !(reply.page != start + i || reply.kind != kind ||
    reply.tree != tree || reply.filled != reply.entries)

def occupied (page count : Nat) : Nat :=
  let first := page * pageLeaves
  if first ≥ count then 0 else min count (first + pageLeaves) - first

def storedValue (raw : Bytes) : Option (Bytes × Note) :=
  if raw.length ≠ storedSize ∧ raw.length ≠ saltedSize then none
  else some (raw.take 8, ⟨(raw.drop 8).take hashBytes,
    (raw.drop (8 + hashBytes)).take noteBytes,
    if raw.length = saltedSize then some (raw.drop storedSize) else none⟩)

def packed (n : Note) : Bytes :=
  n.leaf ++ n.payload ++ match n.salt with
    | some salt => 1 :: salt
    | none => 0 :: List.replicate saltBytes 0

def copiedTag (record : Bytes) := (record.drop hashBytes).take tagBytes

def checkedHints (t : Tree) : Except HintError HintInput := do
  let some r := t.observed | throw .history
  if r ≠ t.root then throw .root
  let tags := (t.pages.flatten.map packed).map copiedTag
  if tags.length > maxNotes then throw .count
  return ⟨t.kind, t.index, tags⟩

def pathBytes (levels pos : Nat) (read : Siblings) (initial : Bytes) :=
  (List.range levels).foldl (fun rec k => rec ++ read k (pos >>> k)) initial

def witnessSize (withLeaf : Bool) :=
  depth * hashBytes + if withLeaf then hashBytes else 0

def sharedPage (p : Nat) (lower upper : Siblings) (withLeaf : Bool) (leaves : List Bytes) :=
  let suffix := pathBytes (depth - pageLevels) p upper []
  leaves.zipIdx.map fun (leaf, off) =>
    pathBytes pageLevels off lower (if withLeaf then leaf else []) ++ suffix

end Ghost.SnapshotPages
`, number(tree, "PageSetPages"), number(tree, "PageLeaves"), number(tree, "PageLevels"), number(tree, "releaseDepth"),
		number(common, "HashLength"), number(tree, "TagBytes"), number(tree, "NoteBytes"), number(tree, "SaltBytes"),
		number(tree, "storedSize"), number(tree, "storedSaltedSize"), number(pir, "NoteRecordSize"), number(pir, "HintSlots"),
		value(pir.TypesInfo.Types[maxCount].Value))
}
