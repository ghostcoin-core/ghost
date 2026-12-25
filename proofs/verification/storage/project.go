// Project the ordered storage operations from the typed node. The backend
// calls are observations. Serialization and database internals stay opaque.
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
	"path/filepath"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"
)

const node = "github.com/ethereum/go-ethereum/"

func require(ok bool, detail string) {
	if !ok {
		panic("review storage projection: " + detail)
	}
}

func compact(s string) string { return strings.Join(strings.Fields(s), " ") }

func show(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return compact(b.String())
}

func expect(n ast.Node, want string) { require(show(n) == compact(want), show(n)) }

func exact(stmts []ast.Stmt, texts ...string) {
	require(len(stmts) == len(texts), "statement count")
	for i, s := range stmts {
		expect(s, texts[i])
	}
}

func source(pkg *packages.Package, filename string) *ast.File {
	for _, file := range pkg.Syntax {
		if filepath.Base(pkg.Fset.Position(file.Pos()).Filename) == filename {
			return file
		}
	}
	panic("missing " + filename)
}

func body(pkg *packages.Package, filename, name string) []ast.Stmt {
	for _, d := range source(pkg, filename).Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Name.Name != name {
			continue
		}
		sig := pkg.TypesInfo.Defs[fn.Name].Type().(*types.Signature)
		if name == "writeBlockWithState" {
			require(sig.Recv().Type().String() == "*"+node+"core.BlockChain", name)
			expect(fn.Type, "func(block *types.Block, receipts []*types.Receipt, state *state.StateDB) error")
		} else {
			require(sig.Recv() == nil, name)
		}
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.IfStmt:
				typ := pkg.TypesInfo.TypeOf(x.Cond).Underlying().(*types.Basic)
				require(typ.Info()&types.IsBoolean != 0, show(x.Cond))
			case *ast.SelectorExpr:
				obj := pkg.TypesInfo.Uses[x.Sel]
				require(obj != nil, show(x))
				if sel := pkg.TypesInfo.Selections[x]; sel != nil {
					require(sel.Obj() == obj && (sel.Kind() == types.MethodVal || sel.Kind() == types.FieldVal), show(x))
				} else if id, ok := x.X.(*ast.Ident); ok {
					if target, ok := map[string]string{
						"rawdb": node + "core/rawdb", "log": node + "log", "ethdb": node + "ethdb",
						"rlp": node + "rlp", "consensus": node + "consensus", "big": "math/big", "os": "os",
					}[id.Name]; ok {
						require(obj.Pkg().Path() == target, show(x))
					}
				}
			}
			return true
		})
		return fn.Body.List
	}
	panic("missing " + name)
}

func number(pkg *packages.Package, expr ast.Expr) uint64 {
	n, ok := constant.Uint64Val(constant.ToInt(pkg.TypesInfo.Types[expr].Value))
	require(ok, show(expr))
	return n
}

// Check each raw writer through its final key/value insertion, including
// the body and header-number entries nested under WriteBlock.
func writers(pkg *packages.Package) {
	chain := func(name string) []ast.Stmt { return body(pkg, "accessors_chain.go", name) }
	exact(chain("WriteTd"),
		"data, err := rlp.EncodeToBytes(td)",
		`if err != nil { log.Crit("Failed to RLP encode block total difficulty", "err", err) }`,
		`if err := db.Put(headerTDKey(number, hash), data); err != nil { log.Crit("Failed to store block total difficulty", "err", err) }`)
	exact(chain("WriteBlock"),
		"WriteBody(db, block.Hash(), block.NumberU64(), block.Body())",
		"WriteHeader(db, block.Header())")
	exact(chain("WriteBody"),
		"data, err := rlp.EncodeToBytes(body)",
		`if err != nil { log.Crit("Failed to RLP encode body", "err", err) }`,
		"WriteBodyRLP(db, hash, number, data)")
	exact(chain("WriteBodyRLP"),
		`if err := db.Put(blockBodyKey(number, hash), rlp); err != nil { log.Crit("Failed to store block body", "err", err) }`)
	exact(chain("WriteHeader"),
		"var ( hash = header.Hash() number = header.Number.Uint64() )",
		"WriteHeaderNumber(db, hash, number)",
		"data, err := rlp.EncodeToBytes(header)",
		`if err != nil { log.Crit("Failed to RLP encode header", "err", err) }`,
		"key := headerKey(number, hash)",
		`if err := db.Put(key, data); err != nil { log.Crit("Failed to store header", "err", err) }`)
	exact(chain("WriteHeaderNumber"),
		"key := headerNumberKey(hash)", "enc := encodeBlockNumber(number)",
		`if err := db.Put(key, enc); err != nil { log.Crit("Failed to store hash to number mapping", "err", err) }`)
	exact(chain("WriteReceipts"),
		"storageReceipts := make([]*types.ReceiptForStorage, len(receipts))",
		"for i, receipt := range receipts { storageReceipts[i] = (*types.ReceiptForStorage)(receipt) }",
		"bytes, err := rlp.EncodeToBytes(storageReceipts)",
		`if err != nil { log.Crit("Failed to encode block receipts", "err", err) }`,
		`if err := db.Put(blockReceiptsKey(number, hash), bytes); err != nil { log.Crit("Failed to store block receipts", "err", err) }`)
	exact(body(pkg, "accessors_state.go", "WritePreimages"),
		`for hash, preimage := range preimages {
			if err := db.Put(preimageKey(hash), preimage); err != nil {
				log.Crit("Failed to store trie preimage", "err", err)
			}
		}`,
		"preimageCounter.Inc(int64(len(preimages)))",
		"preimageHitCounter.Inc(int64(len(preimages)))")
}

func keyShapes(pkg *packages.Package) string {
	schema := func(name string) []ast.Stmt { return body(pkg, "schema.go", name) }
	encode := schema("encodeBlockNumber")
	exact(encode, "enc := make([]byte, 8)", "binary.BigEndian.PutUint64(enc, number)", "return enc")
	width := int(number(pkg, encode[0].(*ast.AssignStmt).Rhs[0].(*ast.CallExpr).Args[1]))
	hash := int(pkg.TypesSizes.Sizeof(pkg.Imports[node+"common"].Types.Scope().Lookup("Hash").Type()))
	exact(schema("headerKey"), "return append(append(headerPrefix, encodeBlockNumber(number)...), hash.Bytes()...)")
	exact(schema("headerTDKey"), "return append(headerKey(number, hash), headerTDSuffix...)")
	exact(schema("headerNumberKey"), "return append(headerNumberPrefix, hash.Bytes()...)")
	exact(schema("blockBodyKey"), "return append(append(blockBodyPrefix, encodeBlockNumber(number)...), hash.Bytes()...)")
	exact(schema("blockReceiptsKey"), "return append(append(blockReceiptsPrefix, encodeBlockNumber(number)...), hash.Bytes()...)")
	exact(schema("preimageKey"), "return append(PreimagePrefix, hash.Bytes()...)")
	letters := map[string]string{}
	for _, d := range source(pkg, "schema.go").Decls {
		decl, ok := d.(*ast.GenDecl)
		if !ok || decl.Tok != token.VAR {
			continue
		}
		for _, spec := range decl.Specs {
			v := spec.(*ast.ValueSpec)
			if len(v.Names) != 1 {
				continue
			}
			name := v.Names[0].Name
			switch name {
			case "headerPrefix", "headerTDSuffix", "headerNumberPrefix", "blockBodyPrefix", "blockReceiptsPrefix", "PreimagePrefix":
				call := v.Values[0].(*ast.CallExpr)
				expect(call.Fun, "[]byte")
				text, err := strconv.Unquote(call.Args[0].(*ast.BasicLit).Value)
				require(err == nil && len(text) > 0, name)
				letters[name] = text
			}
		}
	}
	require(len(letters) == 6, "key declarations")
	var out []string
	for _, k := range []struct {
		kind, prefix string
		extra        int
	}{
		{"td", "headerPrefix", width + len(letters["headerTDSuffix"])},
		{"body", "blockBodyPrefix", width}, {"number", "headerNumberPrefix", 0},
		{"header", "headerPrefix", width}, {"receipts", "blockReceiptsPrefix", width},
		{"preimage", "PreimagePrefix", 0},
	} {
		text := letters[k.prefix]
		out = append(out, fmt.Sprintf("  | .%s => (%d, %d)", k.kind, text[0], len(text)+hash+k.extra))
	}
	return strings.Join(out, "\n")
}

func batch(stmts []ast.Stmt) string {
	require(len(stmts) == 4, "block batch")
	var terms []string
	for _, s := range stmts {
		term := map[string]string{
			"rawdb.WriteTd(blockBatch, block.Hash(), block.NumberU64(), externTd)":       "[⟨⟨.td, some b.height, b.hash⟩, b.difficulty + ptd⟩]",
			"rawdb.WriteBlock(blockBatch, block)":                                        "[⟨⟨.body, some b.height, b.hash⟩, b.body⟩,\n   ⟨⟨.number, none, b.hash⟩, b.height⟩,\n   ⟨⟨.header, some b.height, b.hash⟩, b.header⟩]",
			"rawdb.WriteReceipts(blockBatch, block.Hash(), block.NumberU64(), receipts)": "[⟨⟨.receipts, some b.height, b.hash⟩, b.receipts⟩]",
			"rawdb.WritePreimages(blockBatch, state.Preimages())":                        "b.preimages.map imageEntry",
		}[show(s)]
		require(term != "", show(s))
		terms = append(terms, term)
	}
	return strings.Join(terms, " ++\n  ")
}

func tail(s []ast.Stmt) {
	exact(s,
		`if err := blockBatch.Write(); err != nil { log.Crit("Failed to write block into disk", "err", err) }`,
		"root, err := state.Commit(block.NumberU64(), bc.chainConfig.IsEnabled(bc.chainConfig.GetEIP161dTransition, block.Number()))",
		"if err != nil { return err }",
		"if bc.triedb.Scheme() == rawdb.PathScheme { return nil }",
		"if bc.cacheConfig.TrieDirtyDisabled { return bc.triedb.Commit(root, false) }",
		"bc.triedb.Reference(root, common.Hash{})",
		"bc.triegc.Push(root, -int64(block.NumberU64()))",
		"current := block.NumberU64()",
		"if current <= TriesInMemory { return nil }",
		"var ( _, nodes, imgs = bc.triedb.Size() limit = common.StorageSize(bc.cacheConfig.TrieDirtyLimit) * 1024 * 1024 )",
		"if nodes > limit || imgs > 4*1024*1024 { bc.triedb.Cap(limit - ethdb.IdealBatchSize) }",
		"chosen := current - TriesInMemory",
		"flushInterval := time.Duration(bc.flushInterval.Load())",
		`if bc.gcproc > flushInterval {
			header := bc.GetHeaderByNumber(chosen)
			if header == nil {
				log.Warn("Reorg in progress, trie commit postponed", "number", chosen)
			} else {
				if chosen < bc.lastWrite+TriesInMemory && bc.gcproc >= 2*flushInterval {
					log.Info("State in memory for too long, committing", "time", bc.gcproc, "allowance", flushInterval, "optimum", float64(chosen-bc.lastWrite)/TriesInMemory)
				}
				bc.triedb.Commit(header.Root, true)
				bc.lastWrite = chosen
				bc.gcproc = 0
			}
		}`,
		`for !bc.triegc.Empty() {
			root, number := bc.triegc.Pop()
			if uint64(-number) > chosen {
				bc.triegc.Push(root, number)
				break
			}
			bc.triedb.Dereference(root)
		}`,
		"return nil")
}

func rejectFlip(s []ast.Stmt, index int, op token.Token) {
	cond := s[index].(*ast.IfStmt).Cond.(*ast.BinaryExpr)
	old := cond.Op
	defer func() {
		cond.Op = old
		require(strings.Contains(fmt.Sprint(recover()), "review storage projection: if"), "accepted altered gate")
	}()
	cond.Op = op
	tail(s)
}

func main() {
	cfg := packages.Config{
		Mode: packages.LoadSyntax, BuildFlags: []string{"-mod=readonly"},
		ParseFile: func(fs *token.FileSet, name string, src []byte) (*ast.File, error) {
			return parser.ParseFile(fs, name, src, parser.SkipObjectResolution)
		},
	}
	pkgs, err := packages.Load(&cfg, "./core", "./core/rawdb", "./log")
	require(err == nil && len(pkgs) == 3 && packages.PrintErrors(pkgs) == 0, fmt.Sprint(err))
	byPath := map[string]*packages.Package{}
	for _, pkg := range pkgs {
		byPath[pkg.PkgPath] = pkg
	}
	core, raw, log := byPath[node+"core"], byPath[node+"core/rawdb"], byPath[node+"log"]
	require(core != nil && raw != nil && log != nil, "node packages")
	exact(body(log, "root.go", "Crit"), "Root().Write(LevelCrit, msg, ctx...)", "os.Exit(1)")
	writers(raw)
	s := body(core, "blockchain.go", "writeBlockWithState")
	require(len(s) == 24, "writer size")
	exact(s[:4],
		"ptd := bc.GetTd(block.ParentHash(), block.NumberU64()-1)",
		"if ptd == nil { return consensus.ErrUnknownAncestor }",
		"externTd := new(big.Int).Add(block.Difficulty(), ptd)",
		"blockBatch := bc.db.NewBatch()")
	tail(s[8:])
	rejectFlip(s[8:], 8, token.LSS)
	rejectFlip(s[8:], 13, token.GEQ)
	keep := s[16].(*ast.IfStmt).Cond.(*ast.BinaryExpr)
	require(core.TypesInfo.TypeOf(keep.X) == types.Typ[types.Uint64], "block number width")
	capTest := s[18].(*ast.IfStmt)
	images := capTest.Cond.(*ast.BinaryExpr).Y.(*ast.BinaryExpr).Y
	capSize := capTest.Body.List[0].(*ast.ExprStmt).X.(*ast.CallExpr).Args[0].(*ast.BinaryExpr).Y
	fmt.Printf(`-- Generated from the typed storage operations by project.go.
import StorageTypes

namespace Ghost.Storage

def window : Nat := %d
def imageLimit : Nat := %d
def idealBatch : Nat := %d

-- First byte and total encoded key length.
def keyShape : Kind → Nat × Nat
%s

def blockBatch (b : Block) (ptd : Nat) : List Entry :=
  %s

def parentHeight (n : Nat) := (n + (2^64 - 1)) %% 2^64

def drain (cut : Nat) : List Ref → List Maintenance
  | [] => []
  | item :: rest => .pop item ::
    if item.height > cut then [.restore item]
    else .release item :: drain cut rest

def cap (c : Cache) : List Maintenance :=
  let limit := c.dirtyMiB * 1024 * 1024
  if c.nodes > limit ∨ c.images > imageLimit then
    [.cap (Int.ofNat limit - Int.ofNat idealBatch) c.capError]
  else []

def flush (c : Cache) (cut : Nat) : List Maintenance :=
  if c.elapsed > c.interval then
    .lookup cut :: match c.chosenRoot with
    | none => []
    | some root => [.flush root c.flushError, .reset cut]
  else []

def maintain (x : Input) : List Maintenance :=
  let n := x.block.height
  .reference x.root :: .push ⟨x.root, n⟩ ::
    if n ≤ window then [] else
      let cut := n - window
      .measure :: (cap x.cache ++ flush x.cache cut ++ drain cut x.cache.queue)

def mode (path archive : Bool) : Mode :=
  if path then .path else if archive then .archive else .cached

def persistTrie (x : Input) : Outcome :=
  match x.mode with
  | .path => ⟨.success, []⟩
  | .archive =>
    match x.archiveError with
    | some e => ⟨.error .archive e, [.archive x.root]⟩
    | none => ⟨.success, [.archive x.root, .ack .archive]⟩
  | .cached => ⟨.success, [.maintain (maintain x)]⟩

def writeState (x : Input) : Outcome :=
  let call := Action.commit x.block.height x.deleteEmpty
  match x.stateError with
  | some e => ⟨.error .state e, [call]⟩
  | none => before [call, .ack .state] (persistTrie x)

def writeBlockWithState (x : Input) : Outcome :=
  let get := Action.getTD x.block.parent (parentHeight x.block.height)
  match x.parentTD with
  | none => ⟨.error .ancestor 0, [get]⟩
  | some ptd =>
    let batch := Action.write (blockBatch x.block ptd)
    if x.batchFailed then ⟨.critical, [get, batch]⟩
    else before [get, batch, .ack .batch] (writeState x)

end Ghost.Storage
`, number(core, keep.Y), number(core, images), number(core, capSize), keyShapes(raw), batch(s[4:8]))
}
