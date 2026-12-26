// Extract marker search controls from typed Go syntax. The source pins
// also bind the parts of the history writer outside the projection.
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
	"strings"

	"golang.org/x/tools/go/packages"
)

const module = "github.com/ethereum/go-ethereum/"
const tree = module + "core/ghosttree"

func require(ok bool, what string) {
	if !ok {
		panic("review marker projection: " + what)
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

const markerCountBody = `{
	if hint.end == 0 || hint.index != index || index == math.MaxUint64 {
		return h.countAt(kind, index, math.MaxUint64)
	}
	lo, hi := uint64(0), h.p.capacity()
	for lo < hi {
		mid := lo + (hi-lo)/2
		previous := lo <= hint.first && hint.first <= hi
		written := hint.first <= mid && mid < hint.end
		occupied := mid < hint.end
		if !previous && !written {
			rec, err := h.read(slot{kind, index, uint32(mid)})
			if err != nil {
				return 0, err
			}
			occupied = rec != nil
		}
		if occupied {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo, nil
}`

const countAtBody = `{
	lo, hi := uint64(0), h.p.capacity()
	for lo < hi {
		mid := lo + (hi-lo)/2
		rec, err := h.read(slot{kind, treeIndex, uint32(mid)})
		if err != nil {
			return 0, err
		}
		if rec != nil && rec.number <= number {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo, nil
}`

const nextFreeBody = `{
	for index := uint64(0); ; index++ {
		count, err := h.markerCount(kind, index, hint)
		if err != nil {
			return slot{}, err
		}
		if count < h.p.capacity() {
			return slot{kind, index, uint32(count)}, nil
		}
		if index == math.MaxUint64 {
			return slot{}, fmt.Errorf("%w: %v exhausted", ErrBadRecord, kind)
		}
	}
}`

const commitHeadBody = `{
	if err := writeHead(batch, tip.number, tip.hash); err != nil {
		return err
	}
	return batch.Write()
}`

const assignBody = `{
			s, ok := nextMarker[r.Kind]
			if !ok {
				var err error
				if s, err = h.nextFree(r.Kind, hints[r.Kind]); err != nil {
					return err
				}
				hints[r.Kind] = markerHint{index: s.treeIndex, first: uint64(s.position)}
			}
			if s.treeIndex == hints[r.Kind].index {
				hints[r.Kind].end = uint64(s.position) + 1
			}
			r.TreeIndex, r.Position, r.Note, r.Salt = s.treeIndex, s.position, [NoteBytes]byte{}, nil
			if s.position < h.lastPosition() {
				nextMarker[r.Kind] = slot{r.Kind, s.treeIndex, s.position + 1}
			} else if s.treeIndex < math.MaxUint64 {
				nextMarker[r.Kind] = slot{r.Kind, s.treeIndex + 1, 0}
			} else {
				nextMarker[r.Kind] = slot{r.Kind, s.treeIndex, 0}
			}
		}`

const updateBody = `{
		if err := flush(); err != nil {
			return err
		}
		batch := h.db.NewBatch()
		next := hints
		if err := h.applyBlock(batch, b.hash, b.number, recs, &next); err != nil {
			return fmt.Errorf("%w: apply block %d: %w", errStaleHistory, b.number, err)
		}
		if err := commitHead(batch, b); err != nil {
			return err
		}
		hints = next
		return nil
}`

func controls(count, original, free, head, assign, update *ast.BlockStmt) {
	exact(count, markerCountBody,
		[2]string{"hint.end == 0", "hint.end != 0"},
		[2]string{"hint.index != index", "hint.index == index"},
		[2]string{"index == math.MaxUint64", "index == 0"},
		[2]string{"hint.first <= hi", "hint.first < hi"},
		[2]string{"hint.first <= mid", "hint.first < mid"},
		[2]string{"occupied := mid < hint.end", "occupied := mid <= hint.end"},
		[2]string{"!previous && !written", "!previous || !written"},
		[2]string{"uint32(mid)", "uint32(lo)"},
		[2]string{"return 0, err", "return 0, nil"})
	exact(original, countAtBody,
		[2]string{"rec.number <= number", "rec.number < number"})
	exact(free, nextFreeBody,
		[2]string{"count < h.p.capacity()", "count <= h.p.capacity()"},
		[2]string{"index == math.MaxUint64", "index > 0"})
	exact(head, commitHeadBody, [2]string{"return batch.Write()", "return nil"})
	exact(assign, assignBody,
		[2]string{"h.nextFree(r.Kind, hints[r.Kind])", "h.nextFree(r.Kind, hints[CoinMarkers])"},
		[2]string{"s.treeIndex == hints[r.Kind].index", "s.treeIndex != hints[r.Kind].index"},
		[2]string{"uint64(s.position) + 1", "uint64(s.position + 1)"},
		[2]string{"s.treeIndex + 1, 0", "s.treeIndex, 0"})
	exact(update, updateBody,
		[2]string{"next := hints", "var next markerHints"},
		[2]string{"recs, &next", "recs, &hints"},
		[2]string{"if err := commitHead(batch, b)", "hints = next; if err := commitHead(batch, b)"},
		[2]string{"hints = next", "next = hints"})
}

func checkShapes(p *packages.Package) int64 {
	scope := p.Types.Scope()
	hints := scope.Lookup("markerHints").Type().Underlying().(*types.Array)
	hint := scope.Lookup("markerHint").Type()
	fields := hint.Underlying().(*types.Struct)
	require(hints.Len() == 4 && types.Identical(hints.Elem(), hint) && fields.NumFields() == 3, "marker array")
	for i, name := range []string{"index", "first", "end"} {
		require(fields.Field(i).Name() == name && types.Identical(fields.Field(i).Type(), types.Typ[types.Uint64]), "hint "+name)
	}
	slot := scope.Lookup("slot").Type().Underlying().(*types.Struct)
	require(types.Identical(slot.Field(1).Type(), types.Typ[types.Uint64]) &&
		types.Identical(slot.Field(2).Type(), types.Typ[types.Uint32]), "marker address")
	require(number(p, "MaxDepth") == 32 && number(p, "CoinMarkers") == 2 && number(p, "DataMarkers") == 3, "marker constants")
	return hints.Len()
}

// Arithmetic and guards translated below are restricted to the checked
// expressions. The widened position in the exclusive end is significant.
func expr(x ast.Expr) string {
	if v := map[string]string{
		"hint.index": "h.index", "hint.first": "h.first", "hint.end": "h.after",
		"hints[r.Kind].index": "h.index", "math.MaxUint64": "maxHeight",
		"index": "index", "lo": "lo", "hi": "hi", "mid": "mid",
		"previous": "previous h lo hi", "written": "written h mid",
		"s.position": "s.position", "s.treeIndex": "s.index", "uint64(s.position)": "position",
		"h.lastPosition()": "cap-1", "k": "kind", "CoinMarkers": "2", "DataMarkers": "3",
	}[compact(show(x))]; v != "" {
		return v
	}
	switch e := x.(type) {
	case *ast.BasicLit:
		if e.Kind == token.INT {
			return e.Value
		}
	case *ast.ParenExpr:
		return "(" + expr(e.X) + ")"
	case *ast.UnaryExpr:
		require(e.Op == token.NOT, show(e))
		return "!" + expr(e.X)
	case *ast.BinaryExpr:
		op := map[token.Token]string{token.ADD: "+", token.SUB: "-", token.QUO: "/",
			token.LSS: " < ", token.LEQ: " ≤ ", token.EQL: " = ", token.NEQ: " ≠ ",
			token.LOR: " ∨ ", token.LAND: " ∧ "}[e.Op]
		require(op != "", show(e))
		if e.Op == token.LAND {
			if _, ok := e.X.(*ast.UnaryExpr); ok {
				op = " && "
			}
		}
		if e.Op == token.ADD && show(e.X) == "lo" {
			op = " + "
		}
		return expr(e.X) + op + expr(e.Y)
	}
	panic("unsupported guard " + show(x))
}

func rhs(stmt ast.Stmt) ast.Expr { return stmt.(*ast.AssignStmt).Rhs[0] }

func address(b *ast.BlockStmt) string {
	parts := rhs(b.List[0]).(*ast.CompositeLit).Elts
	return "⟨" + expr(parts[1]) + "," + expr(parts[2]) + "⟩"
}

func layout(length int64, kind, count, assign *ast.BlockStmt) {
	k := kind.List[0].(*ast.ReturnStmt).Results[0]
	filter := count.List[0].(*ast.IfStmt)
	loop := count.List[2].(*ast.ForStmt).Body.List
	stage := assign.List[2].(*ast.IfStmt)
	same := strings.TrimPrefix(expr(stage.Cond), "s.")
	advance := assign.List[4].(*ast.IfStmt)
	roll := advance.Else.(*ast.IfStmt)
	fmt.Printf(`-- Generated from the typed markerCount and applyBlock controls.
import SnapshotCount

namespace Ghost.MarkerSearch
open Ghost.Quota

def maxHeight : Nat := 2^64 - 1
def maxPosition : Nat := 2^32 - 1

structure Hint where
  index : Nat
  first : Nat
  after : Nat
  deriving DecidableEq

def cold : Hint := ⟨0,0,0⟩

def bypass (h : Hint) (index : Nat) := decide (%s)
def pivot (lo hi : Nat) := %s
def previous (h : Hint) (lo hi : Nat) := decide (%s)
def written (h : Hint) (mid : Nat) := decide (%s)
def predicted (h : Hint) (mid : Nat) := decide (%s)
def needsProbe (h : Hint) (lo hi mid : Nat) := %s

def start (index position : Nat) : Hint := ⟨index,position,0⟩
def stage (h : Hint) (index position : Nat) : Hint :=
  if %s then {h with after := %s} else h

def recordMarker (kind : Nat) := decide (%s)

def kinds : Nat := %d

structure Address where
  index : Nat
  position : Nat
  deriving DecidableEq

def next (cap : Nat) (s : Address) : Address :=
  if %s then %s
  else if %s then %s
  else %s

end Ghost.MarkerSearch
`, expr(filter.Cond), expr(rhs(loop[0])), expr(rhs(loop[1])), expr(rhs(loop[2])), expr(rhs(loop[3])),
		expr(loop[4].(*ast.IfStmt).Cond), same, expr(rhs(stage.Body.List[0])), expr(k), length,
		expr(advance.Cond), address(advance.Body), expr(roll.Cond), address(roll.Body), address(roll.Else.(*ast.BlockStmt)))
}

func main() {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax}, "./core/ghosttree", "./core/rawdb")
	if err != nil {
		panic(err)
	}
	require(len(pkgs) == 2 && packages.PrintErrors(pkgs) == 0, "typed marker packages")
	p, db := pkgs[0], pkgs[1]
	if p.PkgPath != tree {
		p, db = db, p
	}
	require(p.PkgPath == tree && db.PkgPath == module+"core/rawdb", "package paths")
	history := func(name string) *ast.FuncDecl { return function(p, name, "*"+tree+".History") }
	kind := function(p, "IsMarkers", tree+".Kind")
	count := history("markerCount")
	writer := history("applyBlock")
	assign := writer.Body.List[5].(*ast.RangeStmt).Body.List[0].(*ast.IfStmt)
	require(show(assign.Cond) == "r.Kind.IsMarkers()", "marker branch")
	apply := history("applyRange")
	walk := rhs(apply.Body.List[5]).(*ast.CallExpr)
	callback := walk.Args[2].(*ast.FuncLit).Body.List
	controls(count.Body, history("countAt").Body, history("nextFree").Body,
		function(p, "commitHead", "").Body, assign.Body, &ast.BlockStmt{List: callback[5:]})

	ordered(kind, "return k == CoinMarkers || k == DataMarkers")
	ordered(function(p, "capacity", tree+".Params"), "return uint64(1) << p.Depth")
	ordered(history("lastPosition"), "return uint32(h.p.capacity() - 1)")
	ordered(history("Sync"), "h.lock.Lock()", "defer h.lock.Unlock()", "h.sync(head, records, false)",
		"errors.Is(err, errStaleHistory)", "h.sync(head, records, true)")
	ordered(history("sync"), "return h.applyRange(tip.number, tip, records)", "h.revertBlock(batch, old.hash)", "return h.applyRange(first, tip, records)")
	ordered(history("ApplyBlock"), "h.lock.Lock()", "defer h.lock.Unlock()", "batch := h.db.NewBatch()",
		"h.applyBlock(batch, blockHash, number, records, new(markerHints))", "batch.Write()")
	ordered(apply, "var hints markerHints", "h.walk(first, tip", "recs, err := records(header)", "if len(recs) == 0",
		"pending = h.db.NewBatch()", "rawdb.WriteGhostTreeBlock(pending, b.hash, encodeBlock(b.number, nil))", "return flush()")
	ordered(writer, "pending := make(map[slot]*stored)", "pending[s]", "return h.read(s)",
		"nextMarker := make(map[Kind]slot)", "for i, r := range records", "if r.Kind.IsMarkers()",
		"s := slot{r.Kind, r.TreeIndex, r.Position}", "if have, err := lookup(s)", "else if have != nil",
		"pending[s] = rec", "slots = append(slots, s)",
		"rawdb.WriteGhostTreeLeaf(batch, uint8(r.Kind), r.TreeIndex, r.Position, rec.encode())",
		"return rawdb.WriteGhostTreeBlock(batch, blockHash, encodeBlock(number, slots))")
	ordered(history("read"), "h.encoded(s)", "if err != nil || enc == nil", "return decodeStored(enc)")
	ordered(history("encoded"), "return rawdb.ReadGhostTreeLeaf(h.db, uint8(s.kind), s.treeIndex, s.position)")
	ordered(function(p, "decodeStored", ""), "storedValue(enc)", "if err != nil", "return nil, err")
	ordered(function(p, "storedValue", ""), "len(enc) != storedSize && len(enc) != storedSaltedSize", "ErrCorruptHistory", "number: binary.BigEndian.Uint64(enc)")
	ordered(function(db, "WriteGhostTreeLeaf", ""), "return db.Put(ghostTreeLeafKey(kind, treeIndex, position), value)")
	ordered(function(db, "ReadGhostTreeLeaf", ""), "return readOptional(db, ghostTreeLeafKey(kind, treeIndex, position))")
	ordered(function(db, "readOptional", ""), "db.Has(key)", "if err != nil || !ok", "return nil, err", "return db.Get(key)")
	layout(checkShapes(p), kind.Body, count.Body, assign.Body)
}
