// Extract the reviewed cursor, walk and empty-run arithmetic. Check the
// surrounding call order and error exits against the parsed Go bodies.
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

var files = token.NewFileSet()

func spell(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, files, n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func sequence(fn *ast.BlockStmt, steps ...string) {
	s := spell(fn)
	for _, step := range steps {
		_, tail, ok := strings.Cut(s, step)
		if !ok {
			panic("missing ordered operation " + step)
		}
		s = tail
	}
}

func rhs(s ast.Stmt, name string, op token.Token) ast.Expr {
	a := s.(*ast.AssignStmt)
	if len(a.Lhs) != 1 || len(a.Rhs) != 1 || a.Tok != op || spell(a.Lhs[0]) != name {
		panic("unexpected assignment " + spell(a))
	}
	return a.Rhs[0]
}

var operators = map[token.Token]string{
	token.ADD: "+", token.SUB: "-", token.QUO: "/", token.LAND: "∧",
	token.EQL: "=", token.GTR: ">", token.GEQ: "≥", token.LSS: "<", token.LEQ: "≤",
}

func render(e ast.Expr, names map[string]string) string {
	if name := names[spell(e)]; name != "" {
		return name
	}
	switch x := e.(type) {
	case *ast.BasicLit:
		if x.Kind == token.INT {
			return x.Value
		}
	case *ast.BinaryExpr:
		if op := operators[x.Op]; op != "" {
			return "(" + render(x.X, names) + " " + op + " " + render(x.Y, names) + ")"
		}
	}
	panic("unsupported expression " + spell(e))
}

func main() {
	f, err := parser.ParseFile(files, os.Args[1], nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	body := map[string]*ast.BlockStmt{}
	var window ast.Expr
	for _, d := range f.Decls {
		switch n := d.(type) {
		case *ast.FuncDecl:
			body[n.Name.Name] = n.Body
		case *ast.GenDecl:
			if n.Tok != token.CONST {
				continue
			}
			for _, s := range n.Specs {
				v := s.(*ast.ValueSpec)
				if v.Names[0].Name == "historyWindow" {
					window = v.Values[0]
				}
			}
		}
	}

	sequence(body["Sync"], "h.p.pageable()", "head == nil || head.Number == nil || !head.Number.IsUint64()",
		"h.lock.Lock()", "defer h.lock.Unlock()", "defer h.clearCache()", "h.sync(head, records, false)", "if errors.Is(err, errStaleHistory)",
		"err = h.sync(head, records, true)", "return err")
	sequence(body["sync"], "if !rebuild", "h.readHead()", "case !ok:", "errStaleHistory",
		"ReadGhostTreeTagged(h.db)", "!tagged", "errStaleHistory", "ReadGhostTreeMarked(h.db)",
		"!marked", "errStaleHistory", "h.checkLayout()", "errStaleHistory", "if old == tip { return nil }",
		"h.header(number, hash)", "errStaleHistory", "return h.applyRange(tip.number, tip, records)",
		"h.commonAncestor(old, tip)", "h.revertBlock(batch, old.hash)", "errStaleHistory",
		"old = blockID{old.number - 1, header.ParentHash}", "commitHead(batch, old)", "return nil",
		"first =", "h.reset()", "return h.applyRange(first, tip, records)")
	sequence(body["header"], "rawdb.ReadHeader(h.db, hash, number)",
		"header == nil || header.Number == nil || !header.Number.IsUint64()",
		"header.Number.Uint64() != number || header.Hash() != hash", "return nil,", "return header, nil")
	sequence(body["commonAncestor"], "for old != cur", "if old.number == 0", "errStaleHistory",
		"h.header(old.number, old.hash)", "errStaleHistory", "old = blockID{old.number - 1, header.ParentHash}",
		"h.header(cur.number, cur.hash)", "if err != nil { return 0, err }",
		"cur = blockID{cur.number - 1, header.ParentHash}", "h.header(old.number, old.hash)",
		"errStaleHistory", "return old.number, nil")
	sequence(body["walk"], "if first == tip.number { return visit(tip) }", "span := tip.number - first",
		"var ends [historyWindow]common.Hash", "for i := splits; i > 0; i--", "ends[i] = tip.hash",
		"for j := uint64(0); j < width; j++", "h.header(tip.number, tip.hash)",
		"tip = blockID{tip.number - 1, header.ParentHash}", "ends[0] = tip.hash",
		"for i := 0; i <= splits; i++", "if i != 0", "tip.hash = ends[i]", "h.walk(first, tip, visit)")
	sequence(body["applyRange"], "var hints markerHints", "if pending == nil { return nil }", "commitHead(pending, last)",
		"pending, count = nil, 0", "h.walk(first, tip,", "h.header(b.number, b.hash)",
		"if err != nil { return err }", "records(header)", "if writeErr := flush(); writeErr != nil { return writeErr }",
		"if len(recs) == 0", "WriteGhostTreeBlock(pending, b.hash, encodeBlock(b.number, nil))",
		"last = b", "count++", "return flush()", "if err := flush(); err != nil { return err }",
		"next := hints", "h.applyBlock(batch, b.hash, b.number, recs, &next)", "errStaleHistory",
		"if err := commitHead(batch, b); err != nil { return err }", "hints = next", "return nil",
		"if err != nil { return err }", "return flush()")
	sequence(body["writeHead"], "WriteGhostTreeTagged(w)", "WriteGhostTreeMarked(w)", "WriteGhostTreeBlock(w, headKey, enc)")
	sequence(body["commitHead"], "writeHead(batch, tip.number, tip.hash)", "return batch.Write()")
	sequence(body["reset"], "DeleteGhostTreeBlock(batch, headKey)", "DeleteGhostTreeTagged(batch)",
		"DeleteGhostTreeMarked(batch)", "batch.Write()", "if err := flush(true); err != nil { return err }",
		"DeleteGhostTreeLeaves(", "DeleteGhostTreePageRoots(", "DeleteGhostTreeTags(", "DeleteGhostTreeMarkers(",
		"return flush(true)")

	normal := body["sync"].List[2].(*ast.IfStmt).Body.List
	choose := body["commonAncestor"].List[0].(*ast.ForStmt).Body.List[0].(*ast.IfStmt)
	walk := body["walk"].List
	step := walk[5].(*ast.ForStmt).Body.List[1].(*ast.ForStmt).Body.List
	back := rhs(step[2], "tip", token.ASSIGN).(*ast.CompositeLit).Elts[0]
	next := walk[7].(*ast.ForStmt).Body.List[0].(*ast.IfStmt).Body.List
	n := rhs(next[1], "tip.number", token.ADD_ASSIGN)
	add := &ast.BinaryExpr{X: next[1].(*ast.AssignStmt).Lhs[0], Op: token.ADD, Y: n}
	parts := rhs(walk[3], "splits", token.DEFINE).(*ast.CallExpr)
	if spell(parts.Fun) != "int" || len(parts.Args) != 1 {
		panic("unexpected split conversion")
	}
	callback := rhs(body["applyRange"].List[5], "err", token.DEFINE).(*ast.CallExpr).Args[2].(*ast.FuncLit)
	empty := callback.Body.List[4].(*ast.IfStmt).Body.List
	names := map[string]string{
		"number": "number", "tip.number": "tip", "head.ParentHash": "parent", "hash": "hash",
		"old.number": "old", "cur.number": "cur", "fork": "fork", "historyWindow": "window",
		"span": "span", "width": "width span", "count": "count",
	}
	fmt.Printf(`-- Generated by project.go from core/ghosttree/sync.go.
import Std

namespace Ghost.History

def fastLink (number tip parent hash : Nat) : Bool :=
  decide %s

def preferOld (old cur : Nat) : Bool := decide %s
def backHeight (n : Nat) : Nat := %s
def revertMore (old fork : Nat) : Bool := decide %s
def atTarget (fork tip : Nat) : Bool := decide %s
def afterFork (fork : Nat) : Nat := %s
def window : Nat := %s
def width (span : Nat) : Nat := %s
def splits (span : Nat) : Nat := %s
def nextFirst (tip : Nat) : Nat := %s
def nextEnd (tip w : Nat) : Nat := %s
def flushNow (count : Nat) : Bool := decide %s

end Ghost.History
`, render(normal[7].(*ast.IfStmt).Cond, names), render(choose.Cond, names),
		render(back, map[string]string{"tip.number": "n"}),
		render(normal[10].(*ast.ForStmt).Cond, names), render(normal[11].(*ast.IfStmt).Cond, names),
		render(rhs(normal[12], "first", token.ASSIGN), names), render(window, nil),
		render(rhs(walk[2], "width", token.DEFINE), names), render(parts.Args[0], names),
		render(rhs(next[0], "first", token.ASSIGN), names),
		render(add, map[string]string{"tip.number": "tip", "width": "w"}),
		render(empty[4].(*ast.IfStmt).Cond, names))
}
