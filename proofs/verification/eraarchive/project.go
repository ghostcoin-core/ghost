// Project bounded batching and range predicates from the Go syntax tree.
// Every translated expression is normalized before checking its surrounding
// function. Reject other shapes instead of reusing a stale model.
package main

import (
	"bytes"
	"crypto/sha256"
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
)

func require(ok bool, what string) {
	if !ok {
		fmt.Fprintln(os.Stderr, "unsupported history syntax:", what)
		os.Exit(1)
	}
}

func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}

// Only closed integer constant expressions or the exact unsigned maximum.
func value(n ast.Expr) string {
	if text(n) == "math.MaxUint64" {
		return "18446744073709551615"
	}
	v, err := types.Eval(token.NewFileSet(), nil, token.NoPos, text(n))
	require(err == nil && v.Value != nil && v.Value.Kind() == constant.Int, "integer: "+text(n))
	i, valid := constant.Uint64Val(v.Value)
	require(valid, "constant out of range")
	return fmt.Sprint(i)
}

var fields = map[string]string{}

func put(name, expr string) {
	require(fields[name] == "", "duplicate "+name)
	fields[name] = expr
}

// Compare formatted operands as well as the operator. Normalizing just
// the operator leaves all operands, control flow and calls under the pin.
type comparison struct {
	scope, left, right, name string
	canonical                token.Token
}

var comparisons = []comparison{
	{"add", "size", "historyBatchBytes-b.size", "over", token.GTR},
	{"add", "len(b.blocks)", "historyBatchBlocks", "atCount", token.EQL},
	{"add", "b.size", "historyBatchBytes", "atBytes", token.GEQ},
	{"writeEra", "j", "step", "belowStep", token.LSS},
	{"writeEra", "j", "last-first", "inRange", token.LEQ},
	{"ExportHistory", "last-i", "step", "end", token.LSS},
}
var lean = map[token.Token]string{
	token.GTR: ">", token.GEQ: "≥", token.LSS: "<", token.LEQ: "≤", token.EQL: "=", token.NEQ: "≠",
}

func compact(n ast.Node) string { return strings.ReplaceAll(text(n), " ", "") }

func observe(scope string, fn *ast.FuncDecl) {
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.BinaryExpr:
			for _, op := range comparisons {
				if scope == op.scope && compact(x.X) == op.left && compact(x.Y) == op.right {
					require(lean[x.Op] != "", op.name)
					put(op.name, lean[x.Op])
					x.Op = op.canonical
				}
			}
		case *ast.CallExpr:
			if scope == "flush" && text(x.Fun) == "b.chain.InsertReceiptChain" {
				require(len(x.Args) == 3, "receipt group")
				put("cutoff", value(x.Args[2]))
				x.Args[2] = ast.NewIdent("cutoff")
			}
			if scope == "ExportHistory" && (text(x.Fun) == "min" || text(x.Fun) == "max") {
				put("head", text(x.Fun))
				x.Fun = ast.NewIdent("head")
			}
		}
		return true
	})
}

var pins = map[string]string{
	"readList":      "c0181343561e9b8a9b1d54e8328222811a7f361c7de73beefb97ae4f96c3aec4",
	"add":           "adf4ab1b0784d094fed579dba2133e2104b788f6b7448d4e92cee26267b53c45",
	"flush":         "d49179f48411960946822069459585567ab61f32767ba45df096ff8a632b4f56",
	"ImportHistory": "3d6b5067d28c00e00a4ca7425657878b62695ecdd69fa291cd9668d8b71e60ac",
	"writeEra":      "285786e9307e8471377ca606e6ddee52832e2b413ca731c6079e8292be52fefd",
	"ExportHistory": "6d343253a202141e7947894bde60d13d1094ebe7ce55f25050b0fba8751f334b",
}

func visit(path string, history bool, fn map[string]*ast.FuncDecl) {
	f, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	require(err == nil, "parse")
	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			if (history && d.Tok != token.CONST) || (!history && d.Tok != token.VAR) {
				continue
			}
			for _, spec := range d.Specs {
				v := spec.(*ast.ValueSpec)
				for _, name := range v.Names {
					tag := map[string]string{"historyBatchBlocks": "blockCap", "historyBatchBytes": "byteCap", "MaxEra1Size": "fileCap"}[name.Name]
					if tag == "" || (tag == "fileCap") == history {
						continue
					}
					require(len(v.Names) == 1 && len(v.Values) == 1 && v.Type == nil, tag)
					put(tag, value(v.Values[0]))
				}
			}
		case *ast.FuncDecl:
			name := d.Name.Name
			if _, exists := pins[name]; !exists || !history {
				continue
			}
			require(fn[name] == nil, "duplicate "+name)
			fn[name] = d
			observe(name, d)
		}
	}
}

func main() {
	require(len(os.Args) == 2, "node root")
	fn := make(map[string]*ast.FuncDecl)
	visit(filepath.Join(os.Args[1], "cmd/utils/cmd.go"), true, fn)
	visit(filepath.Join(os.Args[1], "internal/era/era.go"), false, fn)
	for name, pin := range pins {
		require(fn[name] != nil, "missing "+name)
		digest := fmt.Sprintf("%x", sha256.Sum256([]byte(text(fn[name]))))
		require(digest == pin, name+" skeleton")
	}
	result := layout
	for name, term := range fields {
		key := "@" + name + "@"
		require(strings.Count(result, key) == 1, "unused "+name)
		result = strings.Replace(result, key, term, 1)
	}
	require(!strings.Contains(result, "@"), "incomplete projection")
	fmt.Print(result)
}

const layout = `-- Generated by project.go from the archive import and export operations.
import EraTypes

namespace Ghost.EraArchive
open Ghost.ReceiptImport

def blockCap : Nat := @blockCap@
def byteCap : Nat := @byteCap@
def maxHeight : Nat := 2^64 - 1
def cutoff : Nat := @cutoff@
def fileCap : Nat := @fileCap@

-- Each element of emitted stands for a successful nonempty flush. A
-- rejected flush stops before processing any subsequent record.
def drain (s : Plan) : Plan :=
  if s.pending.isEmpty then s else { emitted := s.emitted ++ [s.pending] }

def prepare (s : Plan) (e : Entry) : Plan :=
  if e.bytes @over@ byteCap - s.bytes then drain s else s

def buffer (s : Plan) (e : Entry) : Plan :=
  { s with pending := s.pending ++ [e], bytes := s.bytes + e.bytes }

def put (s : Plan) (e : Entry) : Plan :=
  let t := buffer (prepare s e) e
  if t.pending.length @atCount@ blockCap ∨ t.bytes @atBytes@ byteCap then drain t else t

def pack (s : Plan) : Batch → Plan
  | [] => drain s
  | e :: es => pack (put s e) es

def batches (xs : Batch) := (pack {} xs).emitted

def files (xss : List Batch) := xss.flatMap batches

def stepOK (step : Nat) := 0 < step ∧ step ≤ fileCap

def lastHeight (active snap last : Nat) := min last (@head@ active snap)

def emitOffset (i last step j : Nat) := j @belowStep@ step ∧ j @inRange@ last - i

abbrev finish (i last step : Nat) := last - i @end@ step

def eligible (file seen : Nat) (c : Cursor) (r : Row) : Prop :=
  let b := r.entry.pair.1
  let n := b.key.number
  n ≤ maxHeight ∧ n = r.index ∧
  (if n = 0 then file = 0 ∧ seen = 0 ∧ b.key.hash = c.last.hash ∧ r.total = c.total
   else c.last.number ≠ maxHeight ∧ n = c.last.number + 1 ∧ b.parent = c.last.hash ∧
     r.total = c.total + b.difficulty) ∧
  r.body = true ∧ r.uncles = true ∧
  r.entry.pair.2.length = b.transactions.length ∧ r.receipts = true

def advance (c : Cursor) (r : Row) : Cursor :=
  if r.entry.pair.1.key.number = 0 then c
  else ⟨r.entry.pair.1.key, c.total + r.entry.pair.1.difficulty⟩

def checked (file : Nat) : Nat → Cursor → List Row → Prop
  | _, _, [] => True
  | seen, c, r :: rs =>
    eligible file seen c r ∧ checked file (seen + 1) (advance c r) rs

def records (rs : List Row) : Batch :=
  (rs.filter (fun r => r.entry.pair.1.key.number != 0)).map Row.entry

def stored (c : Calls) (xs : Batch) : Result :=
  let args := fetched (payload xs)
  call {c with limit := cutoff} args.1 args.2

end Ghost.EraArchive
`
