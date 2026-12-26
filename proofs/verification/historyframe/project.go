// Check the typed storage codec and project the coverage guards.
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

func require(ok bool, msg string) {
	if !ok {
		panic("review history frame mapping: " + msg)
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

var bodies = map[string]string{
	"encodeBlock": `{
  enc := make([]byte, 8, 8+len(slots)*slotSize)
  binary.BigEndian.PutUint64(enc, number)
  for _, s := range slots {
   var b [slotSize]byte
   b[0] = byte(s.kind)
   binary.BigEndian.PutUint64(b[1:], s.treeIndex)
   binary.BigEndian.PutUint32(b[9:], s.position)
   enc = append(enc, b[:]...)
  }
  return enc
 }`,
	"blockFrame": `{
  if len(enc) < 8 || (len(enc)-8)%slotSize != 0 {
   return 0, nil, fmt.Errorf("%w: block entry of %d bytes", ErrCorruptHistory, len(enc))
  }
  return binary.BigEndian.Uint64(enc), enc[8:], nil
 }`,
	"decodeSlots": `{
  if len(b) == 0 { return nil }
  slots := make([]slot, len(b)/slotSize)
  for i := range slots {
   slots[i] = slot{Kind(b[0]), binary.BigEndian.Uint64(b[1:]), binary.BigEndian.Uint32(b[9:])}
   b = b[slotSize:]
  }
  return slots
 }`,
	"decodeBlock": `{
  number, b, err := blockFrame(enc)
  if err != nil { return 0, nil, err }
  return number, decodeSlots(b), nil
 }`,
	"readHead": `{
  enc, err := rawdb.ReadGhostTreeBlock(h.db, headKey)
  if err != nil || enc == nil { return 0, common.Hash{}, false, err }
  if len(enc) != headSize {
   return 0, common.Hash{}, false, fmt.Errorf("%w: head of %d bytes", ErrCorruptHistory, len(enc))
  }
  return binary.BigEndian.Uint64(enc), common.BytesToHash(enc[8:]), true, nil
 }`,
	"coveredBlock": `{
  headNumber, headHash, ok, err := h.readHead()
  if err != nil { return nil, err }
  if !ok { return nil, fmt.Errorf("%w: no history head", ErrHistoryNotReady) }
  if headNumber < number {
   return nil, fmt.Errorf("%w: history at block %d, anchor at %d", ErrHistoryNotReady, headNumber, number)
  }
  if rawdb.ReadCanonicalHash(h.db, headNumber) != headHash {
   return nil, fmt.Errorf("%w: history head %d %x not canonical", ErrHistoryNotReady, headNumber, headHash)
  }
  enc, err := rawdb.ReadGhostTreeBlock(h.db, anchor)
  if err != nil { return nil, err }
  if enc == nil { return nil, fmt.Errorf("%w: anchor %x not applied", ErrHistoryNotReady, anchor) }
  applied, slots, err := blockFrame(enc)
  if err != nil { return nil, err }
  if applied != number {
   return nil, fmt.Errorf("%w: anchor %x applied at %d", ErrCorruptHistory, anchor, applied)
  }
  return slots, nil
 }`,
	"coveredSlots": `{
  b, err := h.coveredBlock(anchor, number)
  if err != nil { return nil, err }
  return decodeSlots(b), nil
 }`,
	"covers": `{
  _, err := h.coveredBlock(anchor, number)
  return err
 }`,
}

func same(name string, b *ast.BlockStmt) bool { return compact(show(b)) == compact(bodies[name]) }

func checked(p *packages.Package) map[string][]ast.Stmt {
	out := make(map[string][]ast.Stmt)
	for _, f := range p.Syntax {
		for _, decl := range f.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			name := fn.Name.Name
			if _, wanted := bodies[name]; !wanted {
				continue
			}
			sig := p.TypesInfo.Defs[fn.Name].Type().(*types.Signature)
			switch name {
			case "readHead", "covers", "coveredSlots", "coveredBlock":
				require(sig.Recv() != nil && sig.Recv().Type().String() == "*"+tree+".History", name)
			default:
				require(sig.Recv() == nil, name)
			}
			require(out[name] == nil && same(name, fn.Body), name+" body")
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch e := n.(type) {
				case *ast.IfStmt:
					require(p.TypesInfo.TypeOf(e.Cond).Underlying().(*types.Basic).Info()&types.IsBoolean != 0, name+" guard")
				case *ast.SelectorExpr:
					obj := p.TypesInfo.Uses[e.Sel]
					require(obj != nil, name+" selector")
					if sel := p.TypesInfo.Selections[e]; sel != nil {
						require(sel.Obj() == obj, name+" binding")
					} else if pkg := map[string]string{"binary": "encoding/binary", "rawdb": module + "core/rawdb", "common": module + "common"}[show(e.X)]; pkg != "" {
						require(obj.Pkg().Path() == pkg, name+" package")
					}
				}
				return true
			})
			out[name] = fn.Body.List
		}
	}
	require(len(out) == len(bodies), "missing function")
	return out
}

func controls() {
	for _, change := range [][3]string{
		{"encodeBlock", "b[0]", "b[1]"},
		{"encodeBlock", "PutUint32(b[9:]", "PutUint32(b[8:]"},
		{"blockFrame", "len(enc) < 8", "len(enc) <= 8"},
		{"blockFrame", "%slotSize != 0", "%slotSize == 0"},
		{"blockFrame", "enc[8:]", "enc[7:]"},
		{"decodeSlots", "return nil", "return []slot{}"},
		{"decodeSlots", "len(b)/slotSize", "len(b)/slotSize + 1"},
		{"decodeSlots", "slots[i]", "slots[0]"},
		{"decodeSlots", "Uint64(b[1:])", "Uint64(b[2:])"},
		{"decodeSlots", "Uint32(b[9:])", "Uint32(b[8:])"},
		{"decodeSlots", "b[slotSize:]", "b[slotSize-1:]"},
		{"decodeBlock", "return 0, nil, err", "return 0, nil, nil"},
		{"readHead", "len(enc) != headSize", "len(enc) < headSize"},
		{"coveredBlock", "if !ok", "if ok"},
		{"coveredBlock", "headNumber < number", "headNumber <= number"},
		{"coveredBlock", "!= headHash", "== headHash"},
		{"coveredBlock", "h.db, anchor", "h.db, headHash"},
		{"coveredBlock", "blockFrame(enc)", "blockFrame(enc[1:])"},
		{"coveredBlock", "applied != number", "applied > number"},
		{"coveredSlots", "decodeSlots(b)", "decodeSlots(nil)"},
		{"covers", "h.coveredBlock(", "h.coveredSlots("},
	} {
		name, from, to := change[0], change[1], change[2]
		require(strings.Count(bodies[name], from) == 1, "ambiguous control "+from)
		altered := strings.Replace(bodies[name], from, to, 1)
		copy, err := parser.ParseFile(token.NewFileSet(), "", "package test\nfunc test() "+altered, parser.SkipObjectResolution)
		if err != nil {
			panic(err)
		}
		require(!same(name, copy.Decls[0].(*ast.FuncDecl).Body), "accepted control "+from)
	}
}

func expr(x ast.Expr) string {
	if label := map[string]string{"len(enc)": "size", "len(b)": "size", "headSize": "headSize", "slotSize": "slotSize", "headNumber": "tip", "number": "number", "applied": "applied"}[show(x)]; label != "" {
		return label
	}
	switch t := x.(type) {
	case *ast.BasicLit:
		if t.Kind == token.INT {
			return t.Value
		}
	case *ast.ParenExpr:
		return "(" + expr(t.X) + ")"
	case *ast.BinaryExpr:
		op := map[token.Token]string{token.LSS: " < ", token.NEQ: " ≠ ", token.LOR: " ∨ ", token.REM: " % ", token.QUO: " / ", token.SUB: "-"}[t.Op]
		require(op != "", show(x))
		return expr(t.X) + op + expr(t.Y)
	}
	panic("unsupported expression " + show(x))
}

func main() {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax}, "./core/ghosttree")
	if err != nil {
		panic(err)
	}
	require(len(pkgs) == 1 && packages.PrintErrors(pkgs) == 0 && pkgs[0].PkgPath == tree, "typed ghosttree")
	p := pkgs[0]
	body := checked(p)
	controls()
	value := func(v constant.Value) uint64 {
		n, ok := constant.Uint64Val(v)
		require(ok, "constant width")
		return n
	}
	size := func(x ast.Expr) uint64 { return value(p.TypesInfo.Types[x].Value) }
	guard := func(name string, i int) string { return expr(body[name][i].(*ast.IfStmt).Cond) }
	frame := body["blockFrame"][1].(*ast.ReturnStmt)
	prefix := p.TypesSizes.Sizeof(p.TypesInfo.TypeOf(frame.Results[0]))
	cut := size(frame.Results[1].(*ast.SliceExpr).Low)
	count := body["decodeSlots"][1].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[1]
	loop := body["decodeSlots"][2].(*ast.RangeStmt).Body.List
	row := loop[0].(*ast.AssignStmt).Rhs[0].(*ast.CompositeLit)
	field := func(i int) (uint64, int64) {
		read := row.Elts[i].(*ast.CallExpr)
		return size(read.Args[0].(*ast.SliceExpr).Low), p.TypesSizes.Sizeof(p.TypesInfo.TypeOf(read))
	}
	treeOff, treeWidth := field(1)
	posOff, posWidth := field(2)
	stride := value(p.Types.Scope().Lookup("slotSize").(*types.Const).Val())
	require(size(loop[1].(*ast.AssignStmt).Rhs[0].(*ast.SliceExpr).Low) == stride, "frame stride")
	fmt.Printf(`-- Generated from the typed block frame, slot loop and coverage gates.
import NodeFormat

namespace Ghost.HistoryFrame
open Ghost.Range

def headerSize : Nat := %d
def slotSize : Nat := %d
def headSize : Nat := %d

def badSize (size : Nat) := decide (%s)
def badHead (size : Nat) := decide (%s)
def behind (tip number : Nat) := decide (%s)
def wrongNumber (applied number : Nat) := decide (%s)
def rowCount (size : Nat) := %s

structure Slot where
  kind : Nat
  tree : Nat
  position : Nat
  deriving DecidableEq

def numberOf (enc : Bytes) := read (enc.take headerSize)
def payload (enc : Bytes) := enc.drop %d

def slotAt (b : Bytes) : Slot :=
  ⟨b.headD 0,read ((b.drop %d).take %d),read ((b.drop %d).take %d)⟩

def step (b : Bytes) := b.drop slotSize

def emitSlot (s : Slot) : Bytes := s.kind :: (be %d s.tree ++ be %d s.position)

def encode (number : Nat) (slots : List Slot) :=
  be headerSize number ++ slots.flatMap emitSlot

end Ghost.HistoryFrame
`, prefix, stride, value(p.Types.Scope().Lookup("headSize").(*types.Const).Val()),
		guard("blockFrame", 0), guard("readHead", 2), guard("coveredBlock", 3), guard("coveredBlock", 10), expr(count),
		cut, treeOff, treeWidth, posOff, posWidth, treeWidth, posWidth)
}
