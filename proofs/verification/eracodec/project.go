// Check the ordered iterator statements and project their control choices,
// section tags and decoder initialization into CodecLayout.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"strconv"
	"strings"
)

func check(ok bool, msg string) {
	if !ok {
		fmt.Fprintln(os.Stderr, "unsupported Era reader AST:", msg)
		os.Exit(1)
	}
}

func text(n ast.Node) string {
	var b bytes.Buffer
	check(format.Node(&b, token.NewFileSet(), n) == nil, "format")
	return strings.Join(strings.Fields(b.String()), " ")
}

type program struct {
	fn     map[string][]ast.Stmt
	values map[string]string
	terms  map[string]string
}

func parse(files []string) program {
	p := program{map[string][]ast.Stmt{}, map[string]string{}, map[string]string{}}
	for _, path := range files {
		f, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
		check(err == nil, "parse")
		pkg := f.Name.Name + "."
		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Body == nil {
					continue
				}
				name := pkg
				if d.Recv != nil {
					name += text(d.Recv.List[0].Type) + "."
				}
				name += d.Name.Name
				check(p.fn[name] == nil, "ambiguous "+name)
				p.fn[name] = d.Body.List
			case *ast.GenDecl:
				if d.Tok != token.CONST && d.Tok != token.VAR {
					continue
				}
				for _, item := range d.Specs {
					spec := item.(*ast.ValueSpec)
					if len(spec.Names) == 1 && len(spec.Values) == 1 {
						name := pkg + spec.Names[0].Name
						check(p.values[name] == "", "ambiguous "+name)
						p.values[name] = text(spec.Values[0])
					}
				}
			}
		}
	}
	return p
}

func (p program) value(name string) string {
	n, err := strconv.ParseUint(p.values[name], 0, 32)
	check(err == nil, name)
	return strconv.FormatUint(n, 10)
}

func (p program) body(name string, length int) []ast.Stmt {
	b := p.fn[name]
	check(len(b) == length, name)
	return b
}

func exact(s ast.Stmt, want string) {
	check(text(s) == want, text(s))
}

func (p program) all(name string, want ...string) {
	for i, s := range p.body(name, len(want)) {
		exact(s, want[i])
	}
}

func (p program) take(s ast.Stmt, key, a, b, av, bv string) {
	var v string
	switch text(s) {
	case a:
		v = av
	case b:
		v = bv
	default:
		check(false, text(s))
	}
	check(p.terms[key] == "" || p.terms[key] == v, "mixed "+key)
	p.terms[key] = v
}

func (p program) decoder() {
	p.all("snappy.NewReader", "return &Reader{r: r, decoded: make([]byte, maxBlockSize), buf: make([]byte, maxEncodedLenOfMaxBlockSize+checksumSize)}")
	p.terms["decoded"] = p.value("snappy.maxBlockSize")
	p.terms["encoded"] = p.value("snappy.maxEncodedLenOfMaxBlockSize")
	p.terms["checksum"] = p.value("snappy.checksumSize")
	b := p.body("snappy.*Reader.Reset", 5)
	p.take(b[0], "source", "r.r = reader", "r.r = r.r", "src", "old.source")
	p.take(b[1], "failure", "r.err = nil", "r.err = io.EOF", "none", "some .eof")
	p.take(b[2], "lo", "r.i = 0", "r.i = 1", "0", "1")
	p.take(b[3], "hi", "r.j = 0", "r.j = 1", "0", "1")
	p.take(b[4], "header", "r.readHeader = false", "r.readHeader = true", "false", "true")
	p.all("era.newSnappyReader", "return snappyReader(e, expectedType, off, nil)")
	p.all("era.snappyReader",
		"r, n, err := e.ReaderAt(expectedType, off)",
		"if err != nil { return nil, 0, err }",
		"if reader, ok := previous.(*snappy.Reader); ok { reader.Reset(r) return reader, int64(n), nil }",
		"return snappy.NewReader(r), int64(n), nil")
	p.terms["size"] = p.value("e2store.headerSize")
	p.all("e2store.*Reader.ReaderAt",
		"typ, length, err := r.ReadMetadataAt(off)",
		"if err != nil { return nil, headerSize, err }",
		"if typ != expectedType { return nil, headerSize, fmt.Errorf(\"wrong type, want %d have %d\", expectedType, typ) }",
		"if length > valueSizeLimit { return nil, headerSize, fmt.Errorf(\"item larger than item size limit %d: have %d\", valueSizeLimit, length) }",
		"return io.NewSectionReader(r.r, off+headerSize, int64(length)), headerSize + int(length), nil")
}

const raw = "era.*RawIterator."
const typed = "era.*Iterator."

func (p program) routes() {
	p.all("era.NewIterator", "inner, err := NewRawIterator(e)", "if err != nil { return nil, err }", "return &Iterator{inner}, nil")
	p.all("era.NewRawIterator", "return &RawIterator{e: e, next: e.m.start}, nil")
	t := p.body(typed+"Next", 2)
	exact(t[0], "r := it.inner")
	p.take(t[1], "typed", "return r.advance(r.Header, r.Body, r.Receipts)", "return r.advance(nil, nil, nil)", "true", "false")
	p.take(p.body(raw+"Next", 1)[0], "raw", "return it.advance(nil, nil, nil)", "return it.advance(it.Header, it.Body, it.Receipts)", "false", "true")
	p.all(typed+"Error", "return it.inner.Error()")
	err := p.body(raw+"Error", 2)
	p.take(err[0], "eof", "if it.err == io.EOF { return nil }", "if it.err != io.EOF { return nil }", "=", "≠")
	exact(err[1], "return it.err")
	p.take(p.body(typed+"Number", 1)[0], "number", "return it.inner.next - 1", "return it.inner.next - 2", "1", "2")
	p.take(p.body(raw+"Number", 1)[0], "number", "return it.next - 1", "return it.next - 2", "1", "2")
	p.all(raw+"clear", "it.Header = nil", "it.Body = nil", "it.Receipts = nil", "it.TotalDifficulty = nil")
}

func (p program) advance() {
	b := p.body(raw+"advance", 14)
	exact(b[0], "it.err = nil")
	p.take(b[1], "end", "if it.e.m.start+it.e.m.count <= it.next { it.clear() return false }", "if it.e.m.start+it.e.m.count < it.next { it.clear() return false }", "≤", "<")
	exact(b[2], "off, err := it.e.readOffset(it.next)")
	p.take(b[3], "index", "if err != nil { it.clear() it.err = err return false }", "if err != nil { it.clear() it.err = err return true }", "false", "true")
	exact(b[4], "var n int64")
	var fields []string
	for i, field := range []string{"Header", "Body", "Receipts", "TotalDifficulty"} {
		stmt := b[5+2*i]
		guard, ok := stmt.(*ast.IfStmt)
		check(ok, field)
		assign, ok := guard.Init.(*ast.AssignStmt)
		check(ok && len(assign.Rhs) == 1, field)
		call, ok := assign.Rhs[0].(*ast.CallExpr)
		check(ok && len(call.Args) >= 2, field)
		var before string
		if i < 3 {
			tag := text(call.Args[1])
			fields = append(fields, p.value("era."+tag))
			before = fmt.Sprintf("if it.%s, n, it.err = snappyReader(it.e.s, %s, off, %s)", field, tag, strings.ToLower(field))
			p.take(b[6+2*i], "offset", "off += n", "off -= n", "+", "-")
		} else {
			tag := text(call.Args[0])
			fields = append(fields, p.value("era."+tag))
			before = fmt.Sprintf("if it.TotalDifficulty, _, it.err = it.e.s.ReaderAt(%s, off)", tag)
		}
		before += "; it.err != nil { it.clear() return "
		p.take(stmt, "field", before+"true }", before+"false }", "true", "false")
	}
	p.terms["tags"] = strings.Join(fields, ", ")
	p.take(b[12], "increment", "it.next += 1", "it.next += 2", "1", "2")
	p.take(b[13], "success", "return true", "return false", "true", "false")
}

func (p program) consume() {
	p.all(typed+"Block",
		"if it.inner.Header == nil || it.inner.Body == nil { return nil, errors.New(\"header and body must be non-nil\") }",
		"var ( header types.Header body types.Body )",
		"if err := rlp.Decode(it.inner.Header, &header); err != nil { return nil, err }",
		"if err := rlp.Decode(it.inner.Body, &body); err != nil { return nil, err }",
		"return types.NewBlockWithHeader(&header).WithBody(body.Transactions, body.Uncles), nil")
	p.all(typed+"Receipts",
		"if it.inner.Receipts == nil { return nil, fmt.Errorf(\"receipts must be non-nil\") }",
		"var receipts types.Receipts", "err := rlp.Decode(it.inner.Receipts, &receipts)", "return receipts, err")
	p.all(typed+"BlockAndReceipts",
		"b, err := it.Block()", "if err != nil { return nil, nil, err }",
		"r, err := it.Receipts()", "if err != nil { return nil, nil, err }", "return b, r, nil")
	p.all(typed+"TotalDifficulty", "td, err := io.ReadAll(it.inner.TotalDifficulty)",
		"if err != nil { return nil, err }", "return new(big.Int).SetBytes(reverseOrder(td)), nil")
}

func main() {
	p := parse(os.Args[1:])
	p.decoder()
	p.routes()
	p.advance()
	p.consume()
	out := layout
	for k, v := range p.terms {
		out = strings.ReplaceAll(out, "@"+k+"@", v)
	}
	check(!strings.Contains(out, "@"), "missing term")
	fmt.Print(out)
}

const layout = `-- Projected from the iterator, section reader and Snappy decoder.
import Std

namespace Ghost.EraCodec

def decodedBytes : Nat := @decoded@
def encodedBytes : Nat := @encoded@ + @checksum@

inductive Fault where
  | eof
  | other (tag : Nat)
  deriving DecidableEq

-- Source identifies the bounded input section. Scratch represents the
-- contents of decoded storage. Only [lo,hi) is pending output.
structure Decoder where
  source : Nat
  error : Option Fault
  lo : Nat
  hi : Nat
  header : Bool
  scratch : List Nat
  deriving DecidableEq

def fresh (src : Nat) : Decoder := ⟨src, none, 0, 0, false, []⟩
def reset (old : Decoder) (src : Nat) : Decoder :=
  ⟨@source@, @failure@, @lo@, @hi@, @header@, old.scratch⟩

def privateReuse : Bool := @typed@
def publicReuse : Bool := @raw@

def select (typed : Bool) := if typed then privateReuse else publicReuse

def sectionHeader : Nat := @size@
def fields : List Nat := [@tags@]
def successor (off : Int) (size : Nat) := off @offset@ (sectionHeader + size : Nat)

def modulus : Nat := 2^64
def exhausted (start count next : Nat) := decide ((start + count) % modulus @end@ next)
def advance (next : Nat) := (next + @increment@) % modulus
def number (next : Nat) := (next + modulus - @number@) % modulus

def moreIndex : Bool := @index@
def moreField : Bool := @field@
def moreSuccess : Bool := @success@

def reported (failure : Option Fault) :=
  if failure @eof@ some .eof then none else failure

end Ghost.EraCodec
`
