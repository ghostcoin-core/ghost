// Check the typed stored history callback and project its sizing and count guards.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
)

const module = "github.com/ethereum/go-ethereum/"

func require(ok bool, what string) {
	if !ok {
		panic("review stored receipt projection: " + what)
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
					} else if pkg, ok := map[string]string{"types": "core/types", "rawdb": "core/rawdb", "ghostpriv": "core/ghostpriv", "rlp": "rlp"}[show(e.X)]; ok {
						require(obj.Pkg().Path() == module+pkg, show(e))
					}
				}
				return true
			})
			return f
		}
	}
	panic("missing " + recv + "." + name)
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

const treeRecordsBody = `{
	hash, number := header.Hash(), header.Number.Uint64()
	body := rawdb.ReadBody(bc.db, hash, number)
	if body == nil {
		return nil, fmt.Errorf("body of block %d missing", number)
	}
	if len(body.Transactions) == 0 {
		return nil, nil
	}
	receipts := rawdb.ReadHistoryReceipts(bc.db, hash, number, len(body.Transactions))
	if len(receipts) != len(body.Transactions) {
		return nil, fmt.Errorf("%d receipts for %d transactions in block %d", len(receipts), len(body.Transactions), number)
	}
	return ghostpriv.HistoryRecords(receipts)
}`
const ReadRawReceiptsBody = `{
	data := ReadReceiptsRLP(db, hash, number)
	return decodeRawReceipts(data, hash)
}`
const ReadHistoryReceiptsBody = `{
	data := ReadReceiptsRLP(db, hash, number)
	if count > 0 && count <= len(data)/4 {
		rows := make([]types.ReceiptForHistory, 0, count+1)
		if rlp.DecodeBytes(data, &rows) == nil {
			out := make(types.Receipts, len(rows))
			for i := range rows {
				out[i] = (*types.Receipt)(&rows[i])
			}
			return out
		}
	}
	return decodeRawReceipts(data, hash)
}`
const decodeRawReceiptsBody = `{
	if len(data) == 0 {
		return nil
	}
	storageReceipts := []*types.ReceiptForStorage{}
	if err := rlp.DecodeBytes(data, &storageReceipts); err != nil {
		log.Error("Invalid receipt array RLP", "hash", hash, "err", err)
		return nil
	}
	receipts := make(types.Receipts, len(storageReceipts))
	for i, storageReceipt := range storageReceipts {
		receipts[i] = (*types.Receipt)(storageReceipt)
	}
	return receipts
}`
const ReceiptForHistoryDecodeRLPBody = `{
	var stored storedReceiptRLP
	if err := s.Decode(&stored); err != nil {
		return err
	}
	if err := (*Receipt)(r).setStatus(stored.PostStateOrStatus); err != nil {
		return err
	}
	r.CumulativeGasUsed = stored.CumulativeGasUsed
	r.Logs = stored.Logs
	return nil
}`
const ReceiptForStorageDecodeRLPBody = `{
	if err := (*ReceiptForHistory)(r).DecodeRLP(s); err != nil {
		return err
	}
	r.Bloom = CreateBloom(Receipts{(*Receipt)(r)})
	return nil
}`
const ReadBodyBody = `{
	data := ReadBodyRLP(db, hash, number)
	if len(data) == 0 {
		return nil
	}
	body := new(types.Body)
	if err := rlp.DecodeBytes(data, body); err != nil {
		log.Error("Invalid block body RLP", "hash", hash, "err", err)
		return nil
	}
	return body
}`
const ReadReceiptsRLPBody = `{
	var data []byte
	db.ReadAncients(func(reader ethdb.AncientReaderOp) error {
		if isCanon(reader, number, hash) {
			data, _ = reader.Ancient(ChainFreezerReceiptTable, number)
			return nil
		}
		data, _ = db.Get(blockReceiptsKey(number, hash))
		return nil
	})
	return data
}`

func expr(e ast.Expr) string {
	if s, ok := map[string]string{
		"count": "count", "len(data)": "bytes", "i": "index", "val.Cap()": "room",
		"len(body.Transactions)": "count", "len(receipts)": "received",
	}[show(e)]; ok {
		return s
	}
	switch x := e.(type) {
	case *ast.BasicLit:
		require(x.Kind == token.INT, show(e))
		return x.Value
	case *ast.BinaryExpr:
		op, ok := map[token.Token]string{
			token.LAND: " ∧ ", token.EQL: " = ", token.NEQ: " ≠ ", token.GTR: " > ", token.GEQ: " ≥ ",
			token.LEQ: " ≤ ", token.QUO: " / ", token.ADD: " + ",
		}[x.Op]
		require(ok, show(x))
		return expr(x.X) + op + expr(x.Y)
	}
	panic("unknown sizing expression " + show(e))
}

func ordered(body *ast.BlockStmt, parts ...string) {
	text := strings.Join(strings.Fields(show(body)), " ")
	for _, part := range parts {
		_, tail, ok := strings.Cut(text, part)
		require(ok, "missing or reordered "+part)
		text = tail
	}
}

func main() {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax}, "./core", "./core/types", "./core/rawdb", "./rlp")
	if err != nil {
		panic(err)
	}
	require(len(pkgs) == 4 && packages.PrintErrors(pkgs) == 0, "typed callback packages")
	get := func(path, name, recv string) *ast.BlockStmt {
		for _, p := range pkgs {
			if p.PkgPath == module+path {
				if recv != "" {
					recv = "*" + p.PkgPath + "." + recv
				}
				return function(p, name, recv).Body
			}
		}
		panic(path)
	}
	raw := func(name string) *ast.BlockStmt { return get("core/rawdb", name, "") }
	reader := raw("ReadHistoryReceipts")
	cb := get("core", "treeRecords", "BlockChain")
	exact(cb, treeRecordsBody,
		[2]string{"body == nil", "body != nil"},
		[2]string{"len(body.Transactions) == 0", "len(body.Transactions) == 1"},
		[2]string{"hash, number, len(body.Transactions)", "hash, number, 0"},
		[2]string{"len(receipts) != len(body.Transactions)", "len(receipts) < len(body.Transactions)"},
		[2]string{"ghostpriv.HistoryRecords(receipts)", "ghostpriv.HistoryRecords(nil)"},
	)
	exact(raw("ReadBody"), ReadBodyBody,
		[2]string{"rlp.DecodeBytes(data, body)", "rlp.DecodeBytes(nil, body)"},
	)
	exact(raw("ReadReceiptsRLP"), ReadReceiptsRLPBody,
		[2]string{"if isCanon", "if !isCanon"},
		[2]string{"reader.Ancient(ChainFreezerReceiptTable, number)", "reader.Ancient(ChainFreezerReceiptTable, number+1)"},
		[2]string{"blockReceiptsKey(number, hash)", "blockReceiptsKey(number+1, hash)"},
	)
	exact(raw("ReadRawReceipts"), ReadRawReceiptsBody,
		[2]string{"decodeRawReceipts(data, hash)", "decodeRawReceipts(nil, hash)"},
	)
	exact(reader, ReadHistoryReceiptsBody,
		[2]string{"count > 0", "count >= 0"},
		[2]string{"count <= len(data)/4", "count <= len(data)/3"},
		[2]string{"count+1", "count"},
		[2]string{"rlp.DecodeBytes(data, &rows) == nil", "rlp.DecodeBytes(data, &rows) != nil"},
		[2]string{"len(rows)", "count"},
		[2]string{"&rows[i]", "&rows[0]"},
		[2]string{"decodeRawReceipts(data, hash)", "decodeRawReceipts(ReadReceiptsRLP(db, hash, number), hash)"},
	)
	exact(raw("decodeRawReceipts"), decodeRawReceiptsBody,
		[2]string{"[]*types.ReceiptForStorage", "[]*types.ReceiptForHistory"},
		[2]string{"receipts[i] =", "receipts[0] ="},
	)
	exact(get("core/types", "DecodeRLP", "ReceiptForStorage"), ReceiptForStorageDecodeRLPBody,
		[2]string{"(*ReceiptForHistory)(r).DecodeRLP(s)", "s.Decode(r)"},
		[2]string{"r.Bloom = CreateBloom(Receipts{(*Receipt)(r)})", "r.Bloom = Bloom{}"},
	)
	exact(get("core/types", "DecodeRLP", "ReceiptForHistory"), ReceiptForHistoryDecodeRLPBody,
		[2]string{"s.Decode(&stored)", "s.Decode(nil)"},
		[2]string{"setStatus(stored.PostStateOrStatus)", "setStatus(nil)"},
		[2]string{"r.CumulativeGasUsed = stored.CumulativeGasUsed", "r.CumulativeGasUsed = 0"},
		[2]string{"r.Logs = stored.Logs", "r.Logs = nil"},
	)

	ordered(get("rlp", "DecodeBytes", ""), "stream.Reset(r, uint64(len(b)))", "stream.Decode(val)", "return err", "len(b) > 0", "return ErrMoreThanOneValue")
	ordered(get("rlp", "decodeListSlice", ""), "s.List()", "size == 0", "reflect.MakeSlice(val.Type(), 0, 0)", "decodeSliceElems(s, val, elemdec)", "return s.ListEnd()")
	elements := get("rlp", "decodeSliceElems", "")
	ordered(elements, "i := 0", "i++", "i >= val.Cap()", "newv := reflect.MakeSlice", "i >= val.Len()", "val.SetLen(i + 1)", "elemdec(s, val.Index(i))", "err == EOL", "break", "val.SetLen(i)")
	ordered(get("rlp", "decodeDecoder", ""), "return val.Addr().Interface().(Decoder).DecodeRLP(s)")
	check := reader.List[1].(*ast.IfStmt)
	room := check.Body.List[0].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[2]
	grow := elements.List[1].(*ast.ForStmt).Body.List[0].(*ast.IfStmt)
	fmt.Printf(`-- Generated from the typed body, receipt and RLP control flow.
import ReceiptReaders
import HistoryRecordCopy

namespace Ghost.HistoryCallback

def attempt (count bytes : Nat) := decide (%s)
def capacity (count : Nat) := %s
def grows (index room : Nat) := decide (%s)
def emptyBody (count : Nat) := decide (%s)
def mismatch (received count : Nat) := decide (%s)

end Ghost.HistoryCallback
`, expr(check.Cond), expr(room), expr(grow.Cond), expr(cb.List[3].(*ast.IfStmt).Cond), expr(cb.List[5].(*ast.IfStmt).Cond))
}
