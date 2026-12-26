// Project the page branch of applyBlock and its persisted-prefix reader.
// A compiled observation copy uses the extracted loops with scripted I/O.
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
		panic("review page commit projection: " + what)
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
			if sig.Recv() == nil || sig.Recv().Type().String() != recv {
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

const prefixBody = `{
 n := 0
 for n < len(leaves) {
  if _, ok := pending[slot{kind, index, first + uint32(n)}]; ok {
   break
  }
  n++
 }
 if n < minLeafScan {
  return 0, nil
 }
 reader, err := rawdb.OpenGhostTreeLeafRange(h.db, uint8(kind), index, first)
 if err != nil || reader == nil {
  return 0, err
 }
 defer reader.Release()
 for j := range n {
  enc, err := reader.Next(first + uint32(j))
  if err != nil || enc == nil {
   return j, err
  }
  rec, err := storedValue(enc)
  if err != nil {
   return j, err
  }
  leaves[j] = rec.leaf
 }
 return n, nil
}`

const lookupBody = `{
 if r, ok := pending[s]; ok {
  return r, nil
 }
 return h.read(s)
}`

const branchBody = `{
 first := r.Position + 1 - PageLeaves
 leaves := make([]common.Hash, PageLeaves)
 read, err := h.readPagePrefix(r.Kind, r.TreeIndex, first, pending, leaves)
 if err != nil {
  return err
 }
 for j := read; j < len(leaves); j++ {
  rec, err := lookup(slot{r.Kind, r.TreeIndex, first + uint32(j)})
  if err != nil {
   return err
  }
  if rec == nil {
   return fmt.Errorf("%w: %v tree %d position %d missing below a full page", ErrCorruptHistory, r.Kind, r.TreeIndex, first+uint32(j))
  }
  leaves[j] = rec.leaf
 }
 root := PageRoot(r.Kind, leaves)
 if err := rawdb.WriteGhostTreePageRoot(batch, uint8(r.Kind), r.TreeIndex, r.Position/PageLeaves, root); err != nil {
  return err
 }
}`

func validate(prefix, apply *ast.FuncDecl) (ast.Stmt, *ast.IfStmt) {
	exact(prefix.Body, prefixBody,
		[2]string{"n < len(leaves)", "n <= len(leaves)"},
		[2]string{"first + uint32(n)", "first + uint32(n) + 1"},
		[2]string{"; ok {", "; !ok {"},
		[2]string{"n < minLeafScan", "n <= minLeafScan"},
		[2]string{"uint8(kind), index, first", "uint8(kind), index + 1, first"},
		[2]string{"err != nil || reader == nil", "err != nil && reader == nil"},
		[2]string{"defer reader.Release()", ""},
		[2]string{"range n", "range len(leaves)"},
		[2]string{"reader.Next(first + uint32(j))", "reader.Next(first)"},
		[2]string{"err != nil || enc == nil", "err != nil && enc == nil"},
		[2]string{"enc == nil {\n   return j, err", "enc == nil {\n   return j + 1, err"},
		[2]string{"storedValue(enc)", "storedValue(nil)"},
		[2]string{"leaves[j] = rec.leaf", "leaves[0] = rec.leaf"})
	ordered(apply, "pending := make(map[slot]*stored)", "lookup := func(s slot) (*stored, error)",
		"for i, r := range records", "s := slot{r.Kind, r.TreeIndex, r.Position}", "if have, err := lookup(s)",
		"rec := &stored{number: number, leaf: r.Leaf, note: r.Note}", "pending[s] = rec",
		"rawdb.WriteGhostTreeLeaf(batch, uint8(r.Kind), r.TreeIndex, r.Position, rec.encode())",
		"rawdb.WriteGhostTreeTag(", "rawdb.WriteGhostTreeMarker(", "if r.Kind.valid() && (uint64(r.Position)+1)%PageLeaves == 0",
		"root := PageRoot(r.Kind, leaves)", "return rawdb.WriteGhostTreeBlock(batch, blockHash, encodeBlock(number, slots))")
	body := apply.Body.List
	lookup := body[1].(*ast.AssignStmt)
	exact(lookup.Rhs[0].(*ast.FuncLit).Body, lookupBody,
		[2]string{"pending[s]; ok", "pending[s]; !ok"}, [2]string{"return r, nil", "return h.read(s)"})
	loop := body[len(body)-2].(*ast.RangeStmt).Body.List
	branch := loop[len(loop)-1].(*ast.IfStmt)
	require(branch.Init == nil && branch.Else == nil, "closing page guard")
	exact(branch.Body, branchBody,
		[2]string{"1 - PageLeaves", "2 - PageLeaves"},
		[2]string{"first, pending, leaves", "first, nil, leaves"},
		[2]string{"j := read;", "j := read + 1;"},
		[2]string{"j < len(leaves)", "j <= len(leaves)"},
		[2]string{"if rec == nil", "if rec != nil"},
		[2]string{"leaves[j] = rec.leaf", "leaves[0] = rec.leaf"},
		[2]string{"PageRoot(r.Kind, leaves)", "PageRoot(Coin, leaves)"},
		[2]string{"r.Position/PageLeaves", "r.Position/PageLeaves + 1"})
	return lookup, branch
}

// Match all other effects above. Render the varying arithmetic directly
// from the resolved guards and assignments, including the uint32 wrap.
func expr(x ast.Expr) string {
	if v := map[string]string{"r.Position": "last", "PageLeaves": "pageSize", "minLeafScan": "threshold",
		"n": "n", "j": "i", "uint64(r.Position)": "last", "k": "kind", "Coin": "0", "Data": "1"}[show(x)]; v != "" {
		return v
	}
	switch e := x.(type) {
	case *ast.ParenExpr:
		return expr(e.X)
	case *ast.BasicLit:
		if e.Kind == token.INT {
			return e.Value
		}
	case *ast.BinaryExpr:
		op := map[token.Token]string{token.ADD: "+", token.QUO: " / ", token.REM: " % ", token.EQL: " = ", token.LSS: " < ", token.LOR: " ∨ "}[e.Op]
		require(op != "", show(e))
		l, r := expr(e.X), expr(e.Y)
		if e.Op == token.REM {
			l = "(" + l + ")"
		}
		return l + op + r
	}
	panic("unsupported expression " + show(x))
}

func layout(p *packages.Package, prefix, valid *ast.FuncDecl, branch *ast.IfStmt) {
	require(number(p, "Coin") == 0 && number(p, "Data") == 1, "kind tags")
	kinds := valid.Body.List[0].(*ast.ReturnStmt).Results[0]
	guard := branch.Cond.(*ast.BinaryExpr)
	require(guard.Op == token.LAND && show(guard.X) == "r.Kind.valid()", "tree guard")
	stmts := branch.Body.List
	first := stmts[0].(*ast.AssignStmt).Rhs[0].(*ast.BinaryExpr)
	require(p.TypesInfo.TypeOf(first).String() == "uint32" && first.Op == token.SUB, "first width")
	size := 8 * p.TypesSizes.Sizeof(p.TypesInfo.TypeOf(first))
	require(size == 32 && p.TypesInfo.TypeOf(guard.Y.(*ast.BinaryExpr).X).String() == "uint64", "closing widths")
	page := stmts[6].(*ast.IfStmt).Init.(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[3]
	threshold := prefix.Body.List[2].(*ast.IfStmt).Cond
	iterate := prefix.Body.List[6].(*ast.RangeStmt)
	retry := iterate.Body.List[1].(*ast.IfStmt).Body.List[0].(*ast.ReturnStmt).Results[0]
	fmt.Printf(`-- Generated from the typed history.go page branch and readPagePrefix.
import PageLease

namespace Ghost.PageCommit
open Ghost.SnapshotPages

abbrev Pending := Nat → Option Note

def pageSize : Nat := %d
def modulus : Nat := %d
def threshold : Nat := %d

def validTree (kind : Nat) := decide (%s)

def closes (valid : Bool) (last : Nat) := valid && decide (%s)

def pageStart (last : Nat) := ((%s) %% modulus + modulus - %s) %% modulus

def pageNumber (last : Nat) := %s

def slotAt (first offset : Nat) := (first + offset) %% modulus

def scanCount (p : Pending) : List Nat → Nat
  | [] => 0
  | i::is => if (p i).isSome then 0 else scanCount p is + 1

def startScan (n : Nat) (disk : Bool) := if %s then false else disk

def retry (i : Nat) := %s

def probe (s : LeafSource) (i : Nat) : Option (Except LeafError Note) :=
  if nextWord s i = .absent then none else some (decodeLeaf i (nextWord s i))

def atSlot (s : LeafSource) (p : Pending) (i : Nat) : Except LeafError Note :=
  match p i with
  | some n => .ok n
  | none => decodeLeaf i (s.point i)

end Ghost.PageCommit
`, number(p, "PageLeaves"), uint64(1)<<size, number(p, "minLeafScan"), expr(kinds), expr(guard.Y),
		expr(first.X), expr(first.Y), expr(page), expr(threshold), expr(retry))
}

func observed(path string, prefix *ast.FuncDecl, lookup ast.Stmt, branch *ast.IfStmt) {
	method := *prefix
	method.Doc = nil
	src := show(&method)
	require(strings.Count(src, "readPagePrefix") == 1 && strings.Count(src, "rawdb.OpenGhostTreeLeafRange") == 1, "iterator adapter")
	src = strings.Replace(src, "readPagePrefix", "observedPrefix", 1)
	src = strings.Replace(src, "rawdb.OpenGhostTreeLeafRange", "observeOpen", 1)
	rows := branch.Body.List
	outer := strings.Replace(show(rows[2]), "h.readPagePrefix", "h.observedPrefix", 1)
	result, err := format.Source([]byte(fmt.Sprintf(`package ghosttree
import (
 "fmt"
 "github.com/ethereum/go-ethereum/common"
)

%s

func(h *History) observedPage(r Record, first uint32, pending map[slot]*stored,leaves []common.Hash) error {
 %s
 %s
 h.db.(*commitDB).read = read
 %s
 %s
 return nil
}
`, src, show(lookup), outer, show(rows[3]), show(rows[4]))))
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
	prefix := history("readPagePrefix")
	lookup, branch := validate(prefix, history("applyBlock"))
	ordered(history("ApplyBlock"), "h.lock.Lock()", "defer h.lock.Unlock()", "rawdb.ReadGhostTreeBlock(",
		"batch := h.db.NewBatch()", "if err := h.applyBlock(batch, blockHash, number, records, new(markerHints)); err != nil { return err }",
		"if err := batch.Write(); err != nil { return err }", "h.clearCache()")
	ordered(history("Sync"), "h.lock.Lock()", "defer h.lock.Unlock()", "h.sync(head, records, false)")
	ordered(history("sync"), "return h.applyRange(first, tip, records)")
	ordered(history("applyRange"), "var hints markerHints", "if err := flush(); err != nil { return err }", "batch := h.db.NewBatch()",
		"next := hints", "if err := h.applyBlock(batch, b.hash, b.number, recs, &next); err != nil", "errStaleHistory",
		"if err := commitHead(batch, b); err != nil { return err }", "hints = next", "return nil")
	ordered(history("read"), "enc, err := h.encoded(s)", "if err != nil || enc == nil { return nil, err }", "return decodeStored(enc)")
	ordered(history("revertBlock"), "if s.kind.valid() && (uint64(s.position)+1)%PageLeaves == 0",
		"rawdb.DeleteGhostTreePageRoot(batch, uint8(s.kind), s.treeIndex, s.position/PageLeaves)")
	layout(p, prefix, function(p, "valid", tree+".Kind"), branch)
	observed(os.Args[1], prefix, lookup, branch)
}
