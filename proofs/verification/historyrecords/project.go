// Project the typed receipt routes, sizing probes and salt group limits.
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
const priv = module + "core/ghostpriv"

func require(ok bool, what string) {
	if !ok {
		panic("review history record projection: " + what)
	}
}
func show(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return b.String()
}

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
					} else if show(e.X) == "ghosttree" {
						require(obj.Pkg().Path() == module+"core/ghosttree", show(e))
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

// Review the complete normalized syntax, then independently change one
// operation in a parsed copy. Every changed copy must fail the same match.
func exact(block *ast.BlockStmt, want string, changes ...[2]string) {
	parse := func(s string) *ast.BlockStmt {
		file, err := parser.ParseFile(token.NewFileSet(), "", "package test\nfunc test() "+s, parser.SkipObjectResolution)
		if err != nil {
			panic(err)
		}
		return file.Decls[0].(*ast.FuncDecl).Body
	}
	expected := show(parse(want))
	matches := func(body *ast.BlockStmt) bool { return show(body) == expected }
	require(matches(block), show(block))
	for _, change := range changes {
		require(strings.Count(want, change[0]) == 1, "ambiguous control "+change[0])
		bad := strings.Replace(want, change[0], change[1], 1)
		require(!matches(parse(bad)), "accepted control "+change[0])
	}
}

const HistoryRecordsBody = `{
	var (
		coinAccount = ghosttree.TreeAccount(ghosttree.Coin)
		dataAccount = ghosttree.TreeAccount(ghosttree.Data)
		out         []ghosttree.Record
		salts       [][SaltSize]byte
	)
	const (
		commitLog     = 8 + 32 + 32 + NoteSize
		dataCommitLog = 8 + 32 + NoteSize
	)
	leaf := func(kind ghosttree.Kind, data []byte, note []byte) ghosttree.Record {
		r := ghosttree.Record{
			Kind:      kind,
			TreeIndex: uint64(binary.BigEndian.Uint32(data[:4])),
			Position:  binary.BigEndian.Uint32(data[4:8]),
			Leaf:      common.BytesToHash(data[8:40]),
		}
		copy(r.Note[:], note)
		return r
	}

	salted := func(kind ghosttree.Kind, data []byte, note []byte) ghosttree.Record {
		r := leaf(kind, data, note)


		if len(salts) == 0 {
			salts = make([][SaltSize]byte, max(1, min(historySaltChunk, cap(out)-len(out))))
		}
		r.Salt = &salts[0]
		salts = salts[1:]
		copy(r.Salt[:], data[len(data)-SaltSize:])
		return r
	}
	for i, receipt := range receipts {
		if receipt == nil {
			return nil, fmt.Errorf("%w: receipt %d", ErrReceiptLog, i)
		}
		for j, l := range receipt.Logs {
			if l == nil {
				return nil, fmt.Errorf("%w: receipt %d, log %d", ErrReceiptLog, i, j)
			}
			if l.Address != coinAccount && l.Address != dataAccount {
				continue
			}


			if len(out) != 0 && len(out) == cap(out) {
				if more := historyRecordRun(receipts[i:], j, coinAccount, dataAccount); more > 1 {
					out = slices.Grow(out, more)
				}
			}
			var topic common.Hash
			if len(l.Topics) > 0 {
				topic = l.Topics[0]
			}
			d := l.Data
			switch {
			case l.Address == coinAccount && topic == topicCommit && len(l.Topics) == 1 && len(d) == commitLog:
				out = append(out, leaf(ghosttree.Coin, d, d[72:]))
			case l.Address == coinAccount && topic == topicCommit && len(l.Topics) == 1 && len(d) == commitLog+SaltSize:
				out = append(out, salted(ghosttree.Coin, d, d[72:72+NoteSize]))
			case l.Address == coinAccount && topic == topicCommit && len(l.Topics) == 1 && len(d) == oldSaltedCommitLogSize:




				out = append(out, salted(ghosttree.Coin, d, d[72:72+oldCommitNoteSize]))
			case l.Address == coinAccount && topic == topicReveal && len(l.Topics) == 2 && len(d) == revealLogSize:
				out = append(out, leaf(ghosttree.Coin, d, d[40:40+NoteSize]))
				out = append(out, ghosttree.Record{Kind: ghosttree.CoinMarkers, Leaf: l.Topics[1]})
			case l.Address == coinAccount && topic == topicReveal && len(l.Topics) == 2 && len(d) == revealLogSizeV1:


				out = append(out, leaf(ghosttree.Coin, d, d[40:40+RevealNoteSize]))
				out = append(out, ghosttree.Record{Kind: ghosttree.CoinMarkers, Leaf: l.Topics[1]})
			case l.Address == coinAccount && topic == topicPolicyReveal && len(l.Topics) == 2 && len(d) == policyRevealLogSize:
				out = append(out, leaf(ghosttree.Coin, d, d[40:40+NoteSize]))
				out = append(out, ghosttree.Record{Kind: ghosttree.CoinMarkers, Leaf: l.Topics[1]})
			case l.Address == dataAccount && topic == topicDataCommit && len(l.Topics) == 1 && len(d) == dataCommitLog:
				out = append(out, leaf(ghosttree.Data, d, d[40:]))
			case l.Address == dataAccount && topic == topicDataCommit && len(l.Topics) == 1 && len(d) == dataCommitLog+SaltSize:
				out = append(out, salted(ghosttree.Data, d, d[40:40+NoteSize]))
			case l.Address == dataAccount && topic == topicDataReveal && len(l.Topics) == 2 && len(d) == 1+20:
				out = append(out, ghosttree.Record{Kind: ghosttree.DataMarkers, Leaf: l.Topics[1]})
			default:
				return nil, fmt.Errorf("%w: receipt %d, log %d", ErrReceiptLog, i, j)
			}
		}
	}
	return out, nil
}`

const historyRecordRunBody = `{
	n, skipped := 0, 0
	for _, receipt := range receipts {
		if receipt == nil || len(receipt.Logs) == 0 {
			return n
		}
		for _, log := range receipt.Logs[first:] {
			if log == nil {
				return n
			}
			switch log.Address {
			case coin:
				n++
				if len(log.Topics) == 2 {
					n++
				}
			case data:
				n++
			default:
				skipped++
				if skipped > n {
					return n
				}
			}
		}
		first = 0
	}
	return n
}`

func controls(history, count *ast.BlockStmt) {
	exact(history, HistoryRecordsBody,
		[2]string{"if receipt == nil", "if receipt != nil"},
		[2]string{"if l == nil", "if l != nil"},
		[2]string{`"%w: receipt %d", ErrReceiptLog, i`, `"%w: receipt %d", ErrReceiptLog, i+1`},
		[2]string{"l.Address != dataAccount", "l.Address == dataAccount"},
		[2]string{"len(out) != 0", "len(out) == 0"},
		[2]string{"len(out) == cap(out)", "len(out) < cap(out)"},
		[2]string{"receipts[i:], j", "receipts[i:], 0"},
		[2]string{"more > 1", "more >= 1"},
		[2]string{"slices.Grow(out, more)", "slices.Grow(out, more-1)"},
		[2]string{"if len(salts) == 0", "if len(salts) < 0"},
		[2]string{"cap(out)-len(out)", "cap(out)+len(out)"},
		[2]string{"&salts[0]", "&salts[1]"},
		[2]string{"salts = salts[1:]", "salts = salts[0:]"},
		[2]string{"data[len(data)-SaltSize:]", "data[:SaltSize]"},
		[2]string{"d[72:72+oldCommitNoteSize]", "d[72:72+NoteSize]"},
		[2]string{"topic == topicPolicyReveal", "topic == topicReveal"},
		[2]string{"len(d) == revealLogSizeV1", "len(d) != revealLogSizeV1"},
		[2]string{"Kind: ghosttree.DataMarkers", "Kind: ghosttree.CoinMarkers"},
		[2]string{"return out, nil", "return nil, nil"},
	)
	exact(count, historyRecordRunBody,
		[2]string{"receipt == nil ||", "receipt != nil ||"},
		[2]string{"len(receipt.Logs) == 0", "len(receipt.Logs) != 0"},
		[2]string{"receipt.Logs[first:]", "receipt.Logs[0:]"},
		[2]string{"if log == nil", "if log != nil"},
		[2]string{"len(log.Topics) == 2", "len(log.Topics) == 1"},
		[2]string{"skipped > n", "skipped >= n"},
		[2]string{"first = 0", "first = 1"},
	)
}

func integer(p *packages.Package, x ast.Expr) uint64 {
	v := p.TypesInfo.Types[x].Value
	require(v != nil && v.Kind() == constant.Int, "integer "+show(x))
	n, ok := constant.Uint64Val(v)
	require(ok, "nonnegative "+show(x))
	return n
}

func expr(p *packages.Package, x ast.Expr) string {
	if v := p.TypesInfo.Types[x].Value; v != nil && v.Kind() == constant.Int {
		return fmt.Sprint(integer(p, x))
	}
	if name, ok := map[string]string{
		"coinAccount": ".coin", "dataAccount": ".data", "l.Address": "h.account",
		"topic": "h.topic", "topicCommit": ".commit", "topicReveal": ".reveal",
		"topicPolicyReveal": ".policy", "topicDataCommit": ".dataCommit", "topicDataReveal": ".dataReveal",
		"len(l.Topics)": "h.topics", "len(log.Topics)": "h.topics", "len(d)": "h.size",
		"len(out)": "used", "cap(out)": "reserved", "n": "needed", "skipped": "skipped", "more": "more",
	}[show(x)]; ok {
		return name
	}
	switch e := x.(type) {
	case *ast.BinaryExpr:
		op, ok := map[token.Token]string{token.LAND: " ∧ ", token.EQL: " = ", token.NEQ: " ≠ ", token.GTR: " > "}[e.Op]
		if e.Op == token.SUB {
			return "(" + expr(p, e.X) + "-" + expr(p, e.Y) + ")"
		}
		require(ok, show(x))
		return expr(p, e.X) + op + expr(p, e.Y)
	case *ast.CallExpr:
		fn := show(e.Fun)
		require((fn == "min" || fn == "max") && len(e.Args) == 2, show(x))
		out := fn + " " + expr(p, e.Args[0]) + " " + expr(p, e.Args[1])
		if fn == "min" {
			return "(" + out + ")"
		}
		return out
	}
	panic("unmapped expression " + show(x))
}

func rhs(s ast.Stmt) ast.Expr { return s.(*ast.AssignStmt).Rhs[0] }
func part(p *packages.Package, s ast.Stmt, size uint64) string {
	value := rhs(s).(*ast.CallExpr).Args[1]
	var kind string
	var offset, width uint64
	var salted bool
	switch v := value.(type) {
	case *ast.CallExpr:
		kind = show(v.Args[0])
		salted = show(v.Fun) == "salted"
		sl := v.Args[2].(*ast.SliceExpr)
		offset = integer(p, sl.Low)
		end := size
		if sl.High != nil {
			end = integer(p, sl.High)
		}
		require(offset <= end && end <= size, show(sl))
		width = end - offset
	case *ast.CompositeLit:
		kind = show(v.Elts[0].(*ast.KeyValueExpr).Value)
	default:
		panic(show(value))
	}
	label, ok := map[string]string{"ghosttree.Coin": "coin", "ghosttree.Data": "data", "ghosttree.CoinMarkers": "coinMarkers", "ghosttree.DataMarkers": "dataMarkers"}[kind]
	require(ok, kind)
	return fmt.Sprintf("⟨.%s,%d,%d,%t⟩", label, offset, width, salted)
}

func failure(guard ast.Stmt) string {
	step := guard.(*ast.IfStmt)
	require(show(step.Cond) == "receipt == nil" || show(step.Cond) == "l == nil", show(step))
	stmt := step.Body.List[0].(*ast.ReturnStmt)
	args := stmt.Results[1].(*ast.CallExpr).Args
	require(show(stmt.Results[0]) == "nil" && show(args[1]) == "ErrReceiptLog", show(stmt))
	index := "none"
	if len(args) == 4 {
		index = "some " + show(args[3])
	}
	return "⟨" + show(args[2]) + "," + index + "⟩"
}

func layout(p *packages.Package, history, count *ast.BlockStmt) {
	salted := rhs(history.List[3]).(*ast.FuncLit).Body.List
	length := rhs(salted[1].(*ast.IfStmt).Body.List[0]).(*ast.CallExpr).Args[1]
	receipts := history.List[4].(*ast.RangeStmt).Body.List
	logs := receipts[1].(*ast.RangeStmt).Body.List
	growth := logs[2].(*ast.IfStmt)
	rules := logs[6].(*ast.SwitchStmt).Body.List
	probe := count.List[1].(*ast.RangeStmt).Body.List[1].(*ast.RangeStmt).Body.List
	weights := probe[1].(*ast.SwitchStmt).Body.List
	bonus := weights[0].(*ast.CaseClause).Body[1].(*ast.IfStmt)
	stop := weights[2].(*ast.CaseClause).Body[1].(*ast.IfStmt)
	fmt.Printf(`-- Generated from the typed Go history record projection.
import Std

namespace Ghost.HistoryRecords

inductive Account where
  | coin | data | other
  deriving DecidableEq

inductive Topic where
  | commit | reveal | policy | dataCommit | dataReveal | other
  deriving DecidableEq

structure Header where
  account : Account
  topic : Topic
  topics : Nat
  size : Nat
  deriving DecidableEq

inductive Kind where
  | coin | data | coinMarkers | dataMarkers
  deriving DecidableEq

structure Part where
  kind : Kind
  offset : Nat
  width : Nat
  salted : Bool
  deriving DecidableEq

def noteSize : Nat := %d
def saltSize : Nat := %d

def ignored (h : Header) := decide (%s)

def route (h : Header) : Option (List Part) :=
  if ignored h then some []
`, number(p, "NoteSize"), number(p, "SaltSize"), expr(p, logs[1].(*ast.IfStmt).Cond))
	require(len(rules) == 10, "receipt cases")
	for _, item := range rules[:9] {
		clause := item.(*ast.CaseClause)
		condition := clause.List[0]
		size := integer(p, condition.(*ast.BinaryExpr).Y.(*ast.BinaryExpr).Y)
		parts := []string{}
		for _, step := range clause.Body {
			parts = append(parts, part(p, step, size))
		}
		fmt.Printf("  else if %s then\n    some [%s]\n", expr(p, condition), strings.Join(parts, ","))
	}
	fmt.Printf(`  else none

def weight (h : Header) : Nat :=
  if h.account = .coin then 1 + if %s then 1 else 0
  else if h.account = .data then 1
  else 0

def stop (needed skipped : Nat) := decide (%s)
def plan (used reserved : Nat) := decide (%s)
def grow (more : Nat) := decide (%s)
def chunk (used reserved : Nat) := %s

structure Entry where
  receipt : Nat
  index : Nat
  header : Header
  deriving DecidableEq

-- Both missing pointers and rejected log shapes return ErrReceiptLog.
-- Only a missing receipt has no log position.
structure Fault where
  receipt : Nat
  index : Option Nat
  deriving DecidableEq

inductive Event where
  | gap
  | item (x : Entry)
  | missing (whereAt : Fault)
  deriving DecidableEq

abbrev Input := List (Option (List (Option Header)))

def events (rs : Input) : List Event :=
  (rs.mapIdx fun i receipt =>
    match receipt with
    | none => [Event.missing %s]
    | some [] => [.gap]
    | some logs => logs.mapIdx fun j log =>
      match log with
      | none => .missing %s
      | some h => .item ⟨i,j,h⟩).flatten

end Ghost.HistoryRecords
`, expr(p, bonus.Cond), expr(p, stop.Cond), expr(p, growth.Cond),
		expr(p, growth.Body.List[0].(*ast.IfStmt).Cond), expr(p, length),
		failure(receipts[0]), failure(logs[0]))
}

func main() {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax}, "./core/ghostpriv")
	if err != nil {
		panic(err)
	}
	require(len(pkgs) == 1 && packages.PrintErrors(pkgs) == 0 && pkgs[0].PkgPath == priv, "typed ghostpriv package")
	p := pkgs[0]
	history := function(p, "HistoryRecords", "").Body
	count := function(p, "historyRecordRun", "").Body
	controls(history, count)
	layout(p, history, count)
}
