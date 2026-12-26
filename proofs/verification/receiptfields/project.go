// Generate the active receipt decisions and index updates from pinned Go.
package main

import (
	"bytes"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"text/template"
)

var files = token.NewFileSet()
var methods = map[string]*ast.BlockStmt{}
var values = map[string]ast.Expr{}
var layouts = map[string][]string{}

func require(ok bool, label string) {
	if !ok {
		panic("receipt mapping: " + label)
	}
}

func text(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, files, n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func read(path string) {
	f, err := parser.ParseFile(files, filepath.Join(os.Args[1], path), nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	for _, d := range f.Decls {
		switch n := d.(type) {
		case *ast.FuncDecl:
			name := n.Name.Name
			if n.Recv != nil {
				name = strings.TrimPrefix(text(n.Recv.List[0].Type), "*") + "." + name
			}
			methods[name] = n.Body
		case *ast.GenDecl:
			for _, spec := range n.Specs {
				switch v := spec.(type) {
				case *ast.ValueSpec:
					if len(v.Names) == 1 && len(v.Values) == 1 {
						values[v.Names[0].Name] = v.Values[0]
					}
				case *ast.TypeSpec:
					if st, ok := v.Type.(*ast.StructType); ok {
						id := f.Name.Name + "." + v.Name.Name
						for _, field := range st.Fields.List {
							for _, name := range field.Names {
								layouts[id] = append(layouts[id], name.Name)
							}
						}
					}
				}
			}
		}
	}
}

func ordered(name string, steps ...string) {
	s := text(methods[name])
	for _, step := range steps {
		_, tail, ok := strings.Cut(s, step)
		require(ok, name+" missing "+step)
		s = tail
	}
}

func number(e ast.Expr) string {
	switch n := e.(type) {
	case *ast.BasicLit:
		v, err := strconv.ParseUint(n.Value, 0, 64)
		if err != nil {
			panic(err)
		}
		return strconv.FormatUint(v, 10)
	case *ast.Ident:
		return number(values[n.Name])
	case *ast.CallExpr:
		require(text(n.Fun) == "uint64" && len(n.Args) == 1, "status conversion")
		return number(n.Args[0])
	}
	panic("unsupported integer")
}

func encoded(name string) string {
	var items []string
	for _, v := range values[name].(*ast.CompositeLit).Elts {
		items = append(items, number(v))
	}
	return "[" + strings.Join(items, ",") + "]"
}

func arms(method, selector string) string {
	for _, stmt := range methods[method].List {
		sw, ok := stmt.(*ast.SwitchStmt)
		if !ok {
			continue
		}
		require(text(sw.Tag) == selector, method+" selector")
		accepted := sw.Body.List[0].(*ast.CaseClause)
		var types []string
		for _, item := range accepted.List {
			types = append(types, number(item))
		}
		return "[" + strings.Join(types, ",") + "]"
	}
	panic("missing receipt switch")
}

func priceKinds() string {
	var priced []string
	for _, name := range []string{"GhostRevealTx", "GhostDataRevealTx", "GhostAccountTx", "GhostPolicyRevealTx",
		"GhostPolicyActionTx", "GhostBundleTx", "GhostPublicRootTx", "GhostBindingTx", "GhostDirectRevealTx"} {
		method := name + ".effectiveGasPrice"
		if text(methods[method]) == "{ return dst.SetUint64(0) }" {
			continue
		}
		ordered(method, "if baseFee == nil", "return dst.Set(tx.GasFeeCap)",
			"tip := dst.Sub(tx.GasFeeCap, baseFee)", "if tip.Cmp(tx.GasTipCap) > 0",
			"tip.Set(tx.GasTipCap)", "return tip.Add(tip, baseFee)")
		priced = append(priced, number(values[name+"Type"]))
	}
	return "[" + strings.Join(priced, ",") + "]"
}

func fieldOrder(id string) string {
	labels := map[string]string{
		"PostStateOrStatus": ".tag r.tag", "CumulativeGasUsed": ".cumulative r.total",
		"Bloom": ".bloom bloom", "Logs": ".logs r.logs", "Address": ".address p.emitter",
		"Topics": ".topics p.topics", "Data": ".data p.data",
	}
	var out []string
	for _, field := range layouts[id] {
		if id == "types.Log" && len(out) == 3 {
			break
		}
		require(labels[field] != "", id+" unexpected "+field)
		out = append(out, labels[field])
	}
	require(len(out) > 0, id+" missing fields")
	return strings.Join(out, ", ")
}

func assignments(body []ast.Stmt, root string) map[string]string {
	known := map[string]string{
		"txs[i].Type()": "tx.kind", "txs[i].Hash()": "tx.hash",
		"txs[i].inner.effectiveGasPrice(new(big.Int), baseFee)": "nodePrice tx h.base",
		"hash": "h.hash", "number": "h.number", "new(big.Int).SetUint64(number)": "h.number",
		"uint(i)": "c.tx", "uint(j)": "j", "rs[i].TxHash": "tx.hash", "logIndex": "j % width",
	}
	if root == "rs[i].Logs[j]." {
		known["uint(i)"] = "i"
	}
	result := map[string]string{}
	for _, stmt := range body {
		a, ok := stmt.(*ast.AssignStmt)
		if !ok {
			continue
		}
		require(len(a.Lhs) == 1 && len(a.Rhs) == 1 && a.Tok == token.ASSIGN, root+" assignment")
		name, matched := strings.CutPrefix(text(a.Lhs[0]), root)
		term := known[text(a.Rhs[0])]
		require(matched && result[name] == "" && term != "", root+name+" rhs")
		result[name] = term
	}
	return result
}

func skipCreation(cond ast.Expr) string {
	var clauses []string
	for {
		x, ok := cond.(*ast.BinaryExpr)
		if !ok || x.Op != token.LAND {
			break
		}
		if text(x.Y) == "!txs[i].IsGhostReveal()" {
			require(text(x.X) == "txs[i].To() == nil", "transaction target")
			return strings.Join(clauses, " && ")
		}
		test := x.Y.(*ast.BinaryExpr)
		require(text(test.X) == "txs[i].Type()" && test.Op == token.NEQ, "excluded transaction type")
		clauses = append([]string{"tx.kind != " + number(test.Y)}, clauses...)
		cond = x.X
	}
	panic("unexpected creation predicate")
}

func step(stmt ast.Stmt, variable, target string) string {
	s := stmt.(*ast.IncDecStmt)
	require(text(s.X) == variable, "counter "+variable)
	if s.Tok == token.INC {
		return target + " + 1"
	}
	require(s.Tok == token.DEC, variable+" step")
	return target + " - 1"
}

func gas(stmt ast.Stmt) string {
	cond := stmt.(*ast.IfStmt)
	require(text(cond.Cond) == "i == 0" && text(cond.Body.List[0]) == "rs[i].GasUsed = rs[i].CumulativeGasUsed", "first cumulative")
	later := cond.Else.(*ast.BlockStmt).List[0].(*ast.AssignStmt)
	diff := later.Rhs[0].(*ast.BinaryExpr)
	require(text(later.Lhs[0]) == "rs[i].GasUsed" && text(diff.X) == "rs[i].CumulativeGasUsed" &&
		text(diff.Y) == "rs[i-1].CumulativeGasUsed" && (diff.Op == token.SUB || diff.Op == token.ADD), "gas difference")
	return "(current + width " + diff.Op.String() + " previous) % width"
}
func checkCodecs() {
	require(fieldOrder("types.storedReceiptRLP") == fieldOrder("rawdb.storedReceiptRLP"), "stored shape disagreement")
	ordered("Receipt.statusEncoding", "if len(r.PostState) == 0", "if r.Status == ReceiptStatusFailed",
		"return receiptStatusFailedRLP", "return receiptStatusSuccessfulRLP", "return r.PostState")
	ordered("Receipt.setStatus", "case bytes.Equal(postStateOrStatus, receiptStatusSuccessfulRLP):", "r.Status = ReceiptStatusSuccessful",
		"case bytes.Equal(postStateOrStatus, receiptStatusFailedRLP):", "r.Status = ReceiptStatusFailed",
		"case len(postStateOrStatus) == len(common.Hash{}):", "r.PostState = postStateOrStatus", "invalid receipt status", "return nil")
	ordered("ReceiptForStorage.EncodeRLP", "outerList := w.List()", "w.WriteBytes((*Receipt)(r).statusEncoding())",
		"w.WriteUint64(r.CumulativeGasUsed)", "logList := w.List()", "for _, log := range r.Logs", "log.EncodeRLP(w)",
		"w.ListEnd(logList)", "w.ListEnd(outerList)", "return w.Flush()")
	ordered("ReceiptForStorage.DecodeRLP", "(*ReceiptForHistory)(r).DecodeRLP(s)", "return err",
		"r.Bloom = CreateBloom(Receipts{(*Receipt)(r)})", "return nil")
	ordered("ReceiptForHistory.DecodeRLP", "var stored storedReceiptRLP", "s.Decode(&stored)", "return err",
		"(*Receipt)(r).setStatus(stored.PostStateOrStatus)", "return err", "r.CumulativeGasUsed = stored.CumulativeGasUsed",
		"r.Logs = stored.Logs", "return nil")
	require(len(methods["ReceiptForStorage.DecodeRLP"].List) == 3 && len(methods["ReceiptForHistory.DecodeRLP"].List) == 6,
		"stored receipt decode structure")
	ordered("Log.EncodeRLP", "w.WriteBytes(obj.Address[:])", "_tmp1 := w.List()", "range obj.Topics",
		"w.WriteBytes(_tmp2[:])", "w.ListEnd(_tmp1)", "w.WriteBytes(obj.Data)", "w.ListEnd(_tmp0)")
	ordered("Receipt.UnmarshalBinary", "if len(b) > 0 && b[0] > 0x7f", "return r.decodeTyped(b)")
	ordered("Receipt.decodeTyped", "return errShortTypedReceipt", "switch b[0]", "rlp.DecodeBytes(b[1:], &data)",
		"return err", "r.Type = b[0]", "return r.setFromRLP(data)", "return ErrTxTypeNotSupported")
	ordered("Receipt.setFromRLP", "r.CumulativeGasUsed, r.Bloom, r.Logs = data.CumulativeGasUsed, data.Bloom, data.Logs",
		"return r.setStatus(data.PostStateOrStatus)")
	ordered("Receipt.MarshalBinary", "if r.Type == LegacyTxType", "&receiptRLP{r.statusEncoding(), r.CumulativeGasUsed, r.Bloom, r.Logs}",
		"r.encodeTyped(data, &buf)")
	ordered("Receipt.encodeTyped", "w.WriteByte(r.Type)", "return rlp.Encode(w, data)")
	ordered("Receipts.EncodeIndex", "&receiptRLP{r.statusEncoding(), r.CumulativeGasUsed, r.Bloom, r.Logs}",
		"w.WriteByte(r.Type)", "switch r.Type", "rlp.Encode(w, data)")
	ordered("Transaction.IsGhostReveal", "switch tx.Type()", "return true", "return false")
}

func checkReads() {
	ordered("WriteReceipts", "make([]*types.ReceiptForStorage, len(receipts))", "storageReceipts[i] = (*types.ReceiptForStorage)(receipt)",
		"rlp.EncodeToBytes(storageReceipts)", "db.Put(blockReceiptsKey(number, hash), bytes)")
	ordered("ReadRawReceipts", "ReadReceiptsRLP(db, hash, number)", "return decodeRawReceipts(data, hash)")
	ordered("decodeRawReceipts", "if len(data) == 0", "return nil",
		"rlp.DecodeBytes(data, &storageReceipts)", "return nil", "receipts[i] = (*types.Receipt)(storageReceipt)", "return receipts")
	ordered("ReadReceipts", "ReadRawReceipts(db, hash, number)", "if receipts == nil", "return nil",
		"ReadBody(db, hash, number)", "if body == nil", "return nil", "ReadHeader(db, hash, number)",
		"if header == nil", "baseFee = big.NewInt(0)", "baseFee = header.BaseFee",
		"receipts.DeriveFields(config, hash, number, time, baseFee, blobGasPrice, body.Transactions)",
		"return nil", "return receipts")
	ordered("receiptLogs.DecodeRLP", "var stored storedReceiptRLP", "s.Decode(&stored)", "return err", "r.Logs = stored.Logs", "return nil")
	ordered("ReadLogs", "ReadReceiptsRLP(db, hash, number)", "if len(data) == 0", "return nil",
		"rlp.DecodeBytes(data, &receipts)", "return nil", "logs[i] = receipt.Logs", "return logs")
	require(len(methods["receiptLogs.DecodeRLP"].List) == 4 && !strings.Contains(text(methods["ReadLogs"]), "erive"), "raw log path")
	ordered("BlockChain.collectLogs", "rawdb.ReadRawReceipts(bc.db, b.Hash(), b.NumberU64())",
		"receipts.DeriveFields(bc.chainConfig, b.Hash(), b.NumberU64(), b.Time(), b.BaseFee(), blobGasPrice, b.Transactions())",
		"log.Error(", "for _, receipt := range receipts", "for _, log := range receipt.Logs", "if removed",
		"log.Removed = true", "logs = append(logs, log)", "return logs")
	ordered("ReadReceipt", "ReadTxLookupEntry(db, hash)", "if blockNumber == nil", "return nil, common.Hash{}, 0, 0",
		"ReadCanonicalHash(db, *blockNumber)", "if blockHash == (common.Hash{})", "return nil, common.Hash{}, 0, 0",
		"ReadHeader(db, blockHash, *blockNumber)", "if blockHeader == nil", "return nil, common.Hash{}, 0, 0",
		"ReadReceipts(db, blockHash, *blockNumber, blockHeader.Time, config)", "for receiptIndex, receipt := range receipts",
		"if receipt.TxHash == hash", "return receipt, blockHash, *blockNumber, uint64(receiptIndex)", "return nil, common.Hash{}, 0, 0")
}

func main() {
	for _, path := range []string{"common/types.go", "core/types/receipt.go", "core/types/log.go", "core/types/gen_log_rlp.go",
		"core/types/transaction.go", "core/types/tx_ghost_private.go", "core/types/tx_ghost_account.go", "core/types/tx_ghost_policy.go",
		"core/types/tx_ghost_action.go", "core/types/tx_ghost_bundle.go", "core/types/tx_ghost_public_root.go",
		"core/types/tx_ghost_direct_reveal.go", "core/rawdb/accessors_chain.go", "core/rawdb/accessors_indexes.go", "core/blockchain.go"} {
		read(path)
	}
	checkCodecs()
	checkReads()
	ordered("Receipts.DeriveFields", "signer := MakeSigner(config, new(big.Int).SetUint64(number), time)", "logIndex := uint(0)",
		"transaction and receipt count mismatch", "if txs[i].Type() == BlobTxType",
		"if txs[i].Type() == GhostAccountTxType", "from, _ = GhostAccountAddress(signer, txs[i])",
		"binding, ok := txs[i].GhostBinding(); ok", "from = binding.Account()", "from, _ = Sender(signer, txs[i])",
		"rs[i].ContractAddress = crypto.CreateAddress(from, txs[i].Nonce())", "rs[i].ContractAddress = common.Address{}", "return nil")
	fn := methods["Receipts.DeriveFields"].List
	require(len(fn) == 5, "derive statement count")
	guard := fn[2].(*ast.IfStmt)
	require(len(guard.Body.List) == 1 && text(guard.Cond) == "len(txs) != len(rs)" &&
		strings.HasPrefix(text(guard.Body.List[0]), "return errors.New("), "derive count guard")
	outer := fn[3].(*ast.ForStmt)
	require(text(outer.Init) == "i := 0" && text(outer.Cond) == "i < len(rs)" && len(outer.Body.List) == 10, "transaction loop")
	body := outer.Body.List
	inner := body[9].(*ast.ForStmt)
	require(text(inner.Init) == "j := 0" && text(inner.Cond) == "j < len(rs[i].Logs)" &&
		text(inner.Post) == "j++" && len(inner.Body.List) == 6, "log loop")
	short := methods["Receipt.decodeTyped"].List[0].(*ast.IfStmt).Cond.(*ast.BinaryExpr)
	require(text(short.X) == "len(b)" && short.Op == token.LEQ, "typed length check")
	output := map[string]any{
		"types": arms("Receipt.decodeTyped", "b[0]"), "indices": arms("Receipts.EncodeIndex", "r.Type"),
		"reveals": arms("Transaction.IsGhostReveal", "tx.Type()"), "priced": priceKinds(),
		"fail": number(values["ReceiptStatusFailed"]), "ok": number(values["ReceiptStatusSuccessful"]),
		"failed": encoded("receiptStatusFailedRLP"), "passed": encoded("receiptStatusSuccessfulRLP"),
		"root": number(values["HashLength"]), "stored": fieldOrder("types.storedReceiptRLP"),
		"consensus": fieldOrder("types.receiptRLP"), "payload": fieldOrder("types.Log"), "short": number(short.Y),
		"excluded": skipCreation(body[7].(*ast.IfStmt).Cond), "gas": gas(body[8]),
		"log": assignments(inner.Body.List, "rs[i].Logs[j]."), "tx": assignments(body, "rs[i]."),
		"next": step(inner.Body.List[5], "logIndex", "j"), "advance": step(outer.Post, "i", "i"),
	}
	t := template.Must(template.New("receipt").Option("missingkey=error").Parse(layout))
	if err := t.Execute(os.Stdout, output); err != nil {
		panic(err)
	}
}

const layout = `-- Generated by project.go from the receipt and raw database paths.
import ReceiptValues

namespace Ghost.ReceiptFields

def nodeTypes : List Nat := {{.types}}
def nodeIndices : List Nat := {{.indices}}
def nodeReveals : List Nat := {{.reveals}}
def nodePriced : List Nat := {{.priced}}

def nodeTag (s : Status) : Bytes :=
  if s.root.length = 0 then
    if s.code = {{.fail}} then {{.failed}} else {{.passed}}
  else s.root

def nodeStatus (b : Bytes) : Option Status :=
  if b = {{.passed}} then some ⟨{{.ok}},[]⟩
  else if b = {{.failed}} then some ⟨{{.fail}},[]⟩
  else if b.length = {{.root}} then some ⟨0,b⟩
  else none

def nodeStored (r : Stored) : List Field :=
  [{{.stored}}]
def nodeCanonical (r : Stored) (bloom : Nat) : List Field :=
  [{{.consensus}}]
def nodePayload (p : Payload) : List Field :=
  [{{.payload}}]

def nodeTyped (n kind : Nat) (body : Option Bytes) : Decode :=
  if n ≤ {{.short}} then .short
  else if nodeTypes.contains kind then
    match body with
    | none => .malformed
    | some b => if (nodeStatus b).isSome then .accepted else .invalidStatus
  else .unsupported

def nodeBase (header : Option (Option Nat)) : Option Nat :=
  match header with
  | none => some 0
  | some b => b

def nodePrice (tx : Tx) (base : Option Nat) : Nat :=
  if nodePriced.contains tx.kind then
    match base with
    | none => tx.cap
    | some b =>
      let diff := (tx.cap : Int) - (b : Int)
      let tip := if diff > (tx.tip : Int) then (tx.tip : Int) else diff
      (tip + (b : Int)).toNat
  else 0

def nodeCreation (tx : Tx) : Option (Nat × Nat) :=
  if tx.toNil && !(nodeReveals.contains tx.kind) &&
    {{.excluded}} then
      some (tx.sender, tx.nonce)
  else none

def nodeGas (i previous current : Nat) : Nat :=
  if i = 0 then current else {{.gas}}

def nodeLog (h : Context) (tx : Tx) (i j : Nat) (p : Payload) : Event :=
  ⟨p, {{.log.BlockNumber}}, {{.log.BlockHash}}, {{.log.TxHash}}, {{.log.TxIndex}}, {{.log.Index}}, false⟩

def nodeNextLog (j : Nat) := {{.next}}
def nodeNextTx (i : Nat) := {{.advance}}
def nodeMismatch (txs rows : Nat) : Bool := txs != rows

def nodeReceipt (h : Context) (c : Cursor) (tx : Tx) (r : Raw) (events : List Event) : Receipt :=
  ⟨{{.tx.Type}}, {{.tx.TxHash}}, {{.tx.EffectiveGasPrice}}, {{.tx.BlockHash}}, {{.tx.BlockNumber}}, {{.tx.TransactionIndex}},
   nodeCreation tx, nodeGas c.tx c.previous r.total, r.status, r.total, events⟩

end Ghost.ReceiptFields
`
