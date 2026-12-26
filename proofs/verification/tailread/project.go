// Project the ordered restore loop and emit a test-only copy that can
// observe iterator operations. Real disk coverage runs separately.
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
	"strings"

	"golang.org/x/tools/go/packages"
)

const module = "github.com/ethereum/go-ethereum/"
const tree = module + "core/ghosttree"

func require(ok bool, what string) {
	if !ok {
		panic("review restore run projection: " + what)
	}
}
func show(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return b.String()
}
func compact(s string) string { return strings.Join(strings.Fields(s), "") }

func function(p *packages.Package, name, recv string) *ast.FuncDecl {
	for _, file := range p.Syntax {
		for _, decl := range file.Decls {
			f, ok := decl.(*ast.FuncDecl)
			if !ok || f.Name.Name != name {
				continue
			}
			sig := p.TypesInfo.Defs[f.Name].Type().(*types.Signature)
			if (sig.Recv() == nil) != (recv == "") || (sig.Recv() != nil && sig.Recv().Type().String() != recv) {
				continue
			}
			ast.Inspect(f.Body, func(n ast.Node) bool {
				switch e := n.(type) {
				case *ast.IfStmt:
					require(p.TypesInfo.TypeOf(e.Cond).Underlying().(*types.Basic).Info()&types.IsBoolean != 0, show(e.Cond))
				case *ast.SelectorExpr:
					obj := p.TypesInfo.Uses[e.Sel]
					require(obj != nil, show(e))
					if sel := p.TypesInfo.Selections[e]; sel != nil {
						require(sel.Obj() == obj, show(e))
					} else if show(e.X) == "rawdb" {
						require(obj.Pkg().Path() == module+"core/rawdb", show(e))
					}
				}
				return true
			})
			return f
		}
	}
	panic("missing " + recv + "." + name)
}

func number(p *packages.Package, name string) uint64 {
	n, ok := constant.Uint64Val(p.Types.Scope().Lookup(name).(*types.Const).Val())
	require(ok, "constant "+name)
	return n
}

func ordered(f *ast.FuncDecl, parts ...string) {
	s := compact(show(f.Body))
	for _, part := range parts {
		var ok bool
		_, s, ok = strings.Cut(s, compact(part))
		require(ok, f.Name.Name+" missing or reordered "+part)
	}
}

// Review the complete normalized syntax, then independently change one
// operation in a parsed copy. Every changed copy must fail the same match.
func exact(block *ast.BlockStmt, want string, changes ...[2]string) {
	matches := func(body *ast.BlockStmt) bool { return compact(show(body)) == compact(want) }
	require(matches(block), show(block))
	for _, change := range changes {
		require(strings.Count(want, change[0]) == 1, "ambiguous control "+change[0])
		bad := strings.Replace(want, change[0], change[1], 1)
		file, err := parser.ParseFile(token.NewFileSet(), "", "package test\nfunc test() "+bad, parser.SkipObjectResolution)
		if err != nil {
			panic(err)
		}
		require(!matches(file.Decls[0].(*ast.FuncDecl).Body), "accepted control "+change[0])
	}
}

const restoreRunLengthBody = `{
 first := slots[0]
 limit := min(len(slots), PageLeaves-int(first.position%PageLeaves))
 size := 1
 for size < limit && slots[size] == (slot{first.kind, first.treeIndex, first.position + uint32(size)}) {
 size++
 }
 return size
 }`

const readRestoreRunBody = `{
 var reader *rawdb.GhostTreeLeafRange
 if len(slots) >= minLeafScan {
 out = slices.Grow(out, len(slots))
 first := slots[0]
 var err error
 reader, err = rawdb.OpenGhostTreeLeafRange(h.db, uint8(first.kind), first.treeIndex, first.position)
 if err != nil {
 return nil, err
 }
 if reader != nil {
 defer reader.Release()
 }
 }
 for _, at := range slots {
 var rec stored
 var err error
 if reader != nil {
 var enc []byte
 enc, err = reader.Next(at.position)
 if err != nil {
 return nil, err
 }
 if enc == nil {
 reader.Release()
 reader = nil
 } else {
 rec, err = storedValue(enc)
 }
 }
 if reader == nil {
 rec, err = h.mustRead(at)
 }
 if err != nil {
 return nil, err
 }
 if rec.number != number {
 return nil, fmt.Errorf("%w: %v index %d position %d belongs to block %d, want %d", ErrCorruptHistory, at.kind, at.treeIndex, at.position, rec.number, number)
 }
 out = append(out, RestoreEntry{Index: at.treeIndex, Position: at.position, Leaf: rec.leaf, Tag: noteTag(&rec.note)})
 }
 return out, nil
 }`

const NextBody = `{
 var empty [4][]RestoreEntry
 h := t.h
 h.lock.RLock()
 defer h.lock.RUnlock()
 n, header, err := h.canonicalHeader(hash)
 if err != nil {
 return empty, err
 }
 if n == 0 || n-1 != t.number || header.ParentHash != t.parent || header.Hash() != hash {
 return empty, fmt.Errorf("%w: block %d does not extend restore history", ErrNotCanonical, n)
 }
 slots, err := h.coveredSlots(hash, n)
 if err != nil {
 return empty, err
 }
 ends := t.ends
 var out [4][]RestoreEntry
 for len(slots) != 0 {
 at := slots[0]
 k := at.kind
 if !k.stored() {
 return empty, fmt.Errorf("%w: invalid history kind %d", ErrCorruptHistory, k)
 }
 s := &ends[k]
 if s.count == h.p.capacity() {
 if s.index == math.MaxUint64 || (k.valid() && len(out[k]) > 0) {
 return empty, fmt.Errorf("%w: invalid %v rollover at block %d", ErrCorruptHistory, k, n)
 }
 *s = treeState{index: s.index + 1}
 }
 if at.treeIndex != s.index || uint64(at.position) != s.count {
 return empty, fmt.Errorf("%w: %v block %d does not continue index %d at %d", ErrCorruptHistory, k, n, s.index, s.count)
 }
 size := restoreRunLength(slots)
 start := len(out[k])
 out[k], err = h.readRestoreRun(slots[:size], n, out[k])
 if err != nil {
 return empty, err
 }
 slots = slots[size:]
 if k.IsMarkers() {
 s.count += uint64(size)
 continue
 }
 for _, entry := range out[k][start:] {
 page := s.restoreAppend(h.p, k, entry.Leaf)
 if s.count%PageLeaves == 0 {
 root, ok, err := rawdb.ReadGhostTreePageRoot(h.db, uint8(k), s.index, entry.Position/PageLeaves)
 if err != nil {
 return empty, err
 }
 if ok && page != root {
 return empty, fmt.Errorf("%w: %v tree %d page %d", ErrPageMismatch, k, s.index, entry.Position/PageLeaves)
 }
 }
 }
 }
 for _, k := range storedKinds {
 s := &ends[k]
 if err := h.checkRestoreEnd(k, n, s); err != nil {
 return empty, err
 }
 if k.valid() {
 want := HeaderRoot(header, k)
 if want == nil || s.frontierRoot(h.p, k) != *want {
 return empty, fmt.Errorf("%w: %v tree %d at block %d", ErrRootMismatch, k, s.index, n)
 }
 }
 }
 t.ends, t.parent, t.number = ends, hash, n
 return out, nil
 }`

const checkRestoreEndBody = `{
 next := slot{k, s.index, uint32(s.count)}
 if s.count == h.p.capacity() {
 if s.index == math.MaxUint64 {
 return nil
 }
 next.treeIndex++
 next.position = 0
 }
 rec, err := h.read(next)
 if err != nil {
 return err
 }
 if rec != nil && rec.number <= n {
 return fmt.Errorf("%w: %v index %d position %d missing from block %d", ErrCorruptHistory, k, next.treeIndex, next.position, n)
 }
 return nil
 }`

func check(size, read, next, last *ast.FuncDecl) {
	exact(size.Body, restoreRunLengthBody,
		[2]string{"PageLeaves-int(first.position%PageLeaves)", "PageLeaves"},
		[2]string{"size := 1", "size := 0"},
		[2]string{"size < limit", "size <= limit"},
		[2]string{"first.treeIndex,", "first.treeIndex+1,"},
		[2]string{"first.position + uint32(size)", "first.position"})
	exact(read.Body, readRestoreRunBody,
		[2]string{"len(slots) >= minLeafScan", "len(slots) > minLeafScan"},
		[2]string{"slices.Grow(out, len(slots))", "nil"},
		[2]string{"first.treeIndex, first.position", "first.treeIndex, 0"},
		[2]string{"defer reader.Release()", ""},
		[2]string{"reader.Next(at.position)", "reader.Next(at.position + 1)"},
		[2]string{"if enc == nil", "if enc != nil"},
		[2]string{"reader.Release()\n reader = nil", "reader = nil"},
		[2]string{"storedValue(enc)", "storedValue(nil)"},
		[2]string{"if reader == nil", "if reader != nil"},
		[2]string{"h.mustRead(at)", "h.mustRead(slots[0])"},
		[2]string{"rec.number != number", "rec.number < number"},
		[2]string{"Tag: noteTag(&rec.note)", "Tag: [TagBytes]byte{}"})
	exact(next.Body, NextBody,
		[2]string{"defer h.lock.RUnlock()", "h.lock.RUnlock()"},
		[2]string{"n-1 != t.number", "n != t.number"},
		[2]string{"header.ParentHash != t.parent", "header.ParentHash == t.parent"},
		[2]string{"h.coveredSlots(hash, n)", "h.coveredSlots(hash, t.number)"},
		[2]string{"!k.stored()", "!k.valid()"},
		[2]string{"s.index == math.MaxUint64", "s.index > math.MaxUint64"},
		[2]string{"k.valid() && len(out[k]) > 0", "len(out[k]) > 0"},
		[2]string{"at.treeIndex != s.index", "at.treeIndex == s.index"},
		[2]string{"uint64(at.position) != s.count", "uint64(at.position) < s.count"},
		[2]string{"start := len(out[k])", "start := 0"},
		[2]string{"slots[:size], n, out[k]", "slots, n, out[k]"},
		[2]string{"slots = slots[size:]", "slots = slots[1:]"},
		[2]string{"s.count += uint64(size)", "s.count++"},
		[2]string{"range out[k][start:]", "range out[k]"},
		[2]string{"s.count%PageLeaves == 0", "s.count%PageLeaves != 0"},
		[2]string{"ok && page != root", "!ok && page != root"},
		[2]string{"h.checkRestoreEnd(k, n, s)", "h.checkRestoreEnd(k, t.number, s)"},
		[2]string{"s.frontierRoot(h.p, k) != *want", "s.frontierRoot(h.p, k) == *want"},
		[2]string{"ends, hash, n", "ends, hash, t.number"})
	exact(last.Body, checkRestoreEndBody,
		[2]string{"next.treeIndex++", "next.treeIndex--"},
		[2]string{"next.position = 0", "next.position = 1"},
		[2]string{"rec.number <= n", "rec.number < n"})
}

func condition(f *ast.FuncDecl, part string) ast.Expr {
	var result ast.Expr
	ast.Inspect(f.Body, func(node ast.Node) bool {
		if s, ok := node.(*ast.IfStmt); ok && strings.Contains(compact(show(s.Cond)), compact(part)) {
			require(result == nil, "ambiguous guard "+part)
			result = s.Cond
		}
		return true
	})
	require(result != nil, part)
	return result
}

// One-to-one arithmetic and predicates in the reviewed control flow.
// The Lean run bound shows where uint32 addition agrees with Nat addition.
func expr(x ast.Expr) string {
	if v := map[string]string{
		"PageLeaves": "pageWidth", "first.position": "first.position", "uint32(size)": "j", "size": "j", "limit": "limit",
		"k": "k", "Coin": "0", "Data": "1", "CoinMarkers": "2", "DataMarkers": "3",
		"len(slots)": "count", "minLeafScan": "threshold", "s.count": "count", "s.index": "index",
		"at.treeIndex": "s.tree", "uint64(at.position)": "s.position", "entry.Position": "pos",
		"rec.number": "actual", "number": "want", "math.MaxUint64": "lastTree", "len(out[k])": "entries",
	}[compact(show(x))]; v != "" {
		return v
	}
	switch e := x.(type) {
	case *ast.BasicLit:
		if e.Kind == token.INT {
			return e.Value
		}
	case *ast.CallExpr:
		if show(e.Fun) == "int" && len(e.Args) == 1 {
			return expr(e.Args[0])
		}
	case *ast.BinaryExpr:
		op := map[token.Token]string{token.ADD: "+", token.SUB: " - ", token.REM: " % ", token.QUO: " / ",
			token.LSS: " < ", token.GEQ: " ≥ ", token.GTR: " > ", token.EQL: " = ", token.NEQ: " ≠ ", token.LOR: " ∨ "}[e.Op]
		require(op != "", show(e))
		return expr(e.X) + op + expr(e.Y)
	}
	panic("unsupported expression " + show(x))
}

func layout(p *packages.Package, size, read, next *ast.FuncDecl) {
	require(number(p, "Coin") == 0 && number(p, "Data") == 1 && number(p, "CoinMarkers") == 2 && number(p, "DataMarkers") == 3, "kind tags")
	lim := size.Body.List[1].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr)
	run := size.Body.List[3].(*ast.ForStmt).Cond.(*ast.BinaryExpr)
	require(run.Op == token.LAND && show(lim.Fun) == "min", "run limit")
	at := run.Y.(*ast.BinaryExpr).Y.(*ast.ParenExpr).X.(*ast.CompositeLit).Elts[2]
	require(p.TypesInfo.TypeOf(at).String() == "uint32" && p.TypesInfo.TypeOf(lim).String() == "int", "position width")
	rollover := condition(next, "s.index == math.MaxUint64").(*ast.BinaryExpr)
	extra := rollover.Y.(*ast.ParenExpr).X.(*ast.BinaryExpr)
	require(rollover.Op == token.LOR && extra.Op == token.LAND && show(extra.X) == "k.valid()", "rollover")
	index := rollover.X.(*ast.BinaryExpr).X
	require(p.TypesInfo.TypeOf(index).String() == "uint64" && p.TypesInfo.TypeOf(condition(next, "uint64(at.position)").(*ast.BinaryExpr).Y.(*ast.BinaryExpr).X).String() == "uint64", "index and count widths")
	marker := function(p, "IsMarkers", tree+".Kind").Body.List[0].(*ast.ReturnStmt).Results[0]
	valid := function(p, "valid", tree+".Kind").Body.List[0].(*ast.ReturnStmt).Results[0]
	var page ast.Expr
	ast.Inspect(next.Body, func(node ast.Node) bool {
		if call, ok := node.(*ast.CallExpr); ok && show(call.Fun) == "rawdb.ReadGhostTreePageRoot" {
			require(page == nil, "page read count")
			page = call.Args[3]
		}
		return true
	})
	require(page != nil, "page number")
	fmt.Printf(`-- Generated from the typed restore run bounds, comparisons and entry fields.
import PageLease
import HistoryCoverage

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

def pageWidth : Nat := %d
def threshold : Nat := %d
def tagWidth : Nat := %d
def positionLimit : Nat := 2^%d
def lastTree : Nat := 2^%d - 1

def marker (k : Nat) := decide (%s)
def isTree (k : Nat) := decide (%s)
def known (k : Nat) := isTree k || marker k

def slotLimit (first : Slot) (length : Nat) :=
  min length (%s)

def consecutive (first : Slot) (j : Nat) : Slot :=
  ⟨first.kind,first.tree,%s⟩

-- Number of additional slots accepted starting at offset j.
def additional (first : Slot) (limit j : Nat) : List Slot → Nat
  | [] => 0
  | x::xs =>
    if %s ∧ x = consecutive first j then
      additional first limit (j+1) xs + 1
    else 0

def runSize (first : Slot) (rest : List Slot) :=
  additional first (slotLimit first (rest.length+1)) 1 rest + 1

def useScan (count : Nat) (disk : Bool) := decide (%s) && disk

def checksPage (count : Nat) := decide (%s)
def pageOf (pos : Nat) := %s

def badRollover (k index entries : Nat) :=
  decide (%s) || (isTree k && decide (%s))

def outOfOrder (s : Slot) (index count : Nat) :=
  decide (%s)

structure Entry where
  index : Nat
  position : Nat
  leaf : Bytes
  tag : Bytes
  deriving DecidableEq

def entry (s : Slot) (n : Note) : Entry :=
  ⟨s.tree,s.position,n.leaf,n.payload.take tagWidth⟩

def otherHeight (actual want : Nat) := decide (%s)

end Ghost.TailRead
`, number(p, "PageLeaves"), number(p, "minLeafScan"), number(p, "TagBytes"),
		8*p.TypesSizes.Sizeof(p.TypesInfo.TypeOf(at)), 8*p.TypesSizes.Sizeof(p.TypesInfo.TypeOf(index)),
		expr(marker), expr(valid), expr(lim.Args[1]), expr(at), expr(run.X), expr(condition(read, "minLeafScan")),
		expr(condition(next, "s.count%PageLeaves")), expr(page), expr(rollover.X), expr(extra.Y),
		expr(condition(next, "uint64(at.position)")), expr(condition(read, "rec.number")))
}

func observed(path string, read *ast.FuncDecl) {
	method := *read
	method.Doc = nil
	src := show(&method)
	for _, r := range [][2]string{
		{"readRestoreRun", "observedTailRun"},
		{"rawdb.GhostTreeLeafRange", "tailScript"},
		{"rawdb.OpenGhostTreeLeafRange", "observeTailOpen"},
	} {
		require(strings.Count(src, r[0]) == 1, "reader adapter "+r[0])
		src = strings.Replace(src, r[0], r[1], 1)
	}
	result, err := format.Source([]byte("package ghosttree\nimport (\n\"fmt\"\n\"slices\"\n)\n" + src))
	if err != nil {
		panic(err)
	}
	if err := os.WriteFile(path, result, 0600); err != nil {
		panic(err)
	}
}

func main() {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax}, "./core/ghosttree")
	if err != nil {
		panic(err)
	}
	require(len(pkgs) == 1 && packages.PrintErrors(pkgs) == 0 && pkgs[0].PkgPath == tree, "typed ghosttree package")
	p := pkgs[0]
	history := func(name string) *ast.FuncDecl { return function(p, name, "*"+tree+".History") }
	size := function(p, "restoreRunLength", "")
	read := history("readRestoreRun")
	next := function(p, "Next", "*"+tree+".RestoreTail")
	check(size, read, next, history("checkRestoreEnd"))
	ordered(function(p, "stored", tree+".Kind"), "return k.valid() || k.IsMarkers()")
	ordered(function(p, "NewRestoreTail", ""), "h.p.pageable()", "h.lock.RLock()", "defer h.lock.RUnlock()", "h.canonicalHeader(anchor)", "h.covers(anchor, n)")
	ordered(function(p, "pageable", tree+".Params"), "p.usable()", "p.Depth < PageLevels")
	ordered(function(p, "capacity", tree+".Params"), "return uint64(1) << p.Depth")
	require(number(p, "PageLeaves") == 1<<number(p, "PageLevels") && number(p, "MaxDepth") == 32, "aligned uint32 pages")
	ordered(history("mustRead"), "h.encoded(s)", "if err != nil", "if enc == nil", "return storedValue(enc)")
	ordered(history("encoded"), "rawdb.ReadGhostTreeLeaf(h.db, uint8(s.kind), s.treeIndex, s.position)")
	ordered(history("read"), "h.encoded(s)", "if err != nil || enc == nil", "return decodeStored(enc)")
	ordered(function(p, "storedValue", ""), "len(enc) != storedSize && len(enc) != storedSaltedSize",
		"binary.BigEndian.Uint64(enc)", "copy(s.leaf[:], enc[8:])", "copy(s.note[:], enc[8+common.HashLength:storedSize])",
		"if len(enc) == storedSaltedSize", "copy(s.salt[:], enc[storedSize:])")
	ordered(function(p, "noteTag", ""), "copy(tag[:], note[:TagBytes])")
	var kinds ast.Expr
	for _, f := range p.Syntax {
		ast.Inspect(f, func(n ast.Node) bool {
			if x, ok := n.(*ast.ValueSpec); ok && len(x.Names) == 1 && x.Names[0].Name == "storedKinds" {
				require(kinds == nil, "unique stored kinds")
				kinds = x.Values[0]
			}
			return true
		})
	}
	require(kinds != nil && compact(show(kinds)) == "[...]Kind{Coin,Data,CoinMarkers,DataMarkers}", "end check order")
	layout(p, size, read, next)
	observed(os.Args[1], read)
}
