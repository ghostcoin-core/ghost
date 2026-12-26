// Run against the selected node. This is a small, closed vocabulary of
// validator statements, not a translator for arbitrary Go.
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
		panic("review validation projection: " + detail)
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

func expect(n ast.Node, want string) {
	require(show(n) == compact(want), show(n))
}

func exact(stmts []ast.Stmt, want ...string) {
	require(len(stmts) == len(want), "statement count")
	for i, s := range stmts {
		expect(s, want[i])
	}
}

// Check resolved objects, not just the spelling of package qualifiers.
// All method calls, including interface dispatches, must have selections.
func method(pkg *packages.Package, file, receiver, name, signature string) []ast.Stmt {
	for _, src := range pkg.Syntax {
		if filepath.Base(pkg.Fset.Position(src.Pos()).Filename) != file {
			continue
		}
		for _, decl := range src.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Name.Name != name {
				continue
			}
			expect(fn.Type, signature)
			sig := pkg.TypesInfo.Defs[fn.Name].Type().(*types.Signature)
			if receiver == "" {
				require(sig.Recv() == nil, name)
			} else {
				require(sig.Recv().Type().String() == "*"+pkg.PkgPath+"."+receiver, name)
			}
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.IfStmt:
					require(pkg.TypesInfo.TypeOf(x.Cond).Underlying().(*types.Basic).Info()&types.IsBoolean != 0, show(x))
				case *ast.SelectorExpr:
					obj := pkg.TypesInfo.Uses[x.Sel]
					require(obj != nil, show(x))
					if sel := pkg.TypesInfo.Selections[x]; sel != nil {
						require(sel.Obj() == obj && (sel.Kind() == types.FieldVal || sel.Kind() == types.MethodVal), show(x))
					} else {
						id := x.X.(*ast.Ident)
						path := map[string]string{
							"math": "math", "fmt": "fmt", "errors": "errors", "types": node + "core/types",
							"ghosttree": node + "core/ghosttree", "ghost": node + "params/ghost",
							"trie": node + "trie", "vars": node + "params/vars",
							"common": node + "common", "consensus": node + "consensus",
							"ghostrules": node + "consensus/ghostrules", "misc": node + "consensus/misc",
							"eip1559": node + "consensus/misc/eip1559",
						}[id.Name]
						require(path != "" && obj.Pkg().Path() == path, show(x))
					}
				}
				return true
			})
			return fn.Body.List
		}
	}
	panic("missing " + name)
}

// Exact syntax includes each initializer, the comparison, all nested branches
// and the returned error. Declarations do not themselves reject a block.
// The order of the Lean terms comes from the actual statements.
type rule struct{ lean, source string }

func statements(rules []rule) map[string]string {
	out := make(map[string]string)
	for _, r := range rules {
		key := compact(r.source)
		_, duplicate := out[key]
		require(!duplicate, key)
		out[key] = r.lean
	}
	return out
}

var bodyRules = statements([]rule{
	{"[issue b.known .known]",
		"if v.bc.HasBlockAndState(block.Hash(), block.NumberU64()) { return ErrKnownBlock }"},
	{"", "header := block.Header()"},
	{"[issue b.engineReject .uncles]",
		"if err := v.engine.VerifyUncles(v.bc, block); err != nil { return err }"},
	{"[compareValues b.uncleHash .uncleHash]",
		`if hash := types.CalcUncleHash(block.Uncles()); hash != header.UncleHash {
			return fmt.Errorf("uncle root hash mismatch (header value %x, calculated %x)", header.UncleHash, hash)
		}`},
	{"[compareValues b.txHash .txHash]",
		`if hash := types.DeriveSha(block.Transactions(), trie.NewStackTrie(nil)); hash != header.TxHash {
			return fmt.Errorf("transaction root hash mismatch (header value %x, calculated %x)", header.TxHash, hash)
		}`},
	{"[withdrawals b]",
		`if header.WithdrawalsHash != nil {
			if block.Withdrawals() == nil { return errors.New("missing withdrawals in block body") }
			if hash := types.DeriveSha(block.Withdrawals(), trie.NewStackTrie(nil)); hash != *header.WithdrawalsHash {
				return fmt.Errorf("withdrawals root hash mismatch (header value %x, calculated %x)", *header.WithdrawalsHash, hash)
			}
		} else if block.Withdrawals() != nil {
			return errors.New("withdrawals present in block body")
		}`},
	{"", "var blobs int"},
	{"[firstSidecar 0 b.txs]",
		`for i, tx := range block.Transactions() {
			blobs += len(tx.BlobHashes())
			if tx.BlobTxSidecar() != nil {
				return fmt.Errorf("unexpected blob sidecar in transaction at index %d", i)
			}
		}`},
	{"[blobCheck gasPerBlob b]",
		`if header.BlobGasUsed != nil {
			if want := *header.BlobGasUsed / vars.BlobTxBlobGasPerBlob; uint64(blobs) != want {
				return fmt.Errorf("blob gas used mismatch (header %v, calculated %v)", *header.BlobGasUsed, blobs*vars.BlobTxBlobGasPerBlob)
			}
		} else {
			if blobs > 0 { return errors.New("data blobs present in block body") }
		}`},
	{"[ancestor b]",
		`if !v.bc.HasBlockAndState(block.ParentHash(), block.NumberU64()-1) {
			if !v.bc.HasBlock(block.ParentHash(), block.NumberU64()-1) {
				return consensus.ErrUnknownAncestor
			}
			return consensus.ErrPrunedAncestor
		}`},
})

var stateRules = statements([]rule{
	{"", "header := block.Header()"},
	{"[compareValues s.gas .gas]",
		`if block.GasUsed() != usedGas {
			return fmt.Errorf("invalid gas used (remote: %d local: %d)", block.GasUsed(), usedGas)
		}`},
	{"", "rbloom := types.CreateBloom(receipts)"},
	{"[compareValues s.bloom .bloom]",
		`if rbloom != header.Bloom {
			return fmt.Errorf("invalid bloom (remote: %x  local: %x)", header.Bloom, rbloom)
		}`},
	{"", "receiptSha := types.DeriveSha(receipts, trie.NewStackTrie(nil))"},
	{"[compareValues s.receipts .receipts]",
		`if receiptSha != header.ReceiptHash {
			return fmt.Errorf("invalid receipt root hash (remote: %x local: %x)", header.ReceiptHash, receiptSha)
		}`},
	{"[issue s.policy .policy]",
		`if ghost.IsRegisteredPolicy(statedb, header.Coinbase) {
			return fmt.Errorf("%w: %v", ErrPolicyCoinbase, header.Coinbase.Hex())
		}`},
	{"treeChecks rootFields s.roots",
		"if err := validateTreeRoots(header, statedb); err != nil { return err }"},
	{"[compareValues s.stateRoot .stateRoot]",
		`if root := statedb.IntermediateRoot(v.config.IsEnabled(v.config.GetEIP161dTransition, header.Number)); header.Root != root {
			return fmt.Errorf("invalid merkle root (remote: %x local: %x) dberr: %w", header.Root, root, statedb.Error())
		}`},
})

func gates(stmts []ast.Stmt, rules map[string]string) string {
	require(len(stmts) == len(rules)+1, "validator statement count")
	expect(stmts[len(stmts)-1], "return nil")
	var terms []string
	seen := make(map[string]bool)
	for _, stmt := range stmts[:len(stmts)-1] {
		key := show(stmt)
		term, ok := rules[key]
		require(ok && !seen[key], "unknown or duplicate gate "+key)
		seen[key] = true
		if term != "" {
			terms = append(terms, term)
		}
	}
	return strings.Join(terms, " ++\n  ")
}

func table(pkg *packages.Package, stmt ast.Stmt, presence bool) string {
	a := stmt.(*ast.AssignStmt)
	require(a.Tok == token.DEFINE && len(a.Lhs) == 1 && len(a.Rhs) == 1, "field table")
	expect(a.Lhs[0], "fields")
	lit := a.Rhs[0].(*ast.CompositeLit)
	if presence {
		expect(lit.Type, "[]struct { name string set bool }")
	} else {
		expect(lit.Type, "[]field")
	}
	var fields []string
	for _, row := range lit.Elts {
		parts := row.(*ast.CompositeLit).Elts
		name, err := strconv.Unquote(parts[0].(*ast.BasicLit).Value)
		require(err == nil && len(name) > 0, show(row))
		field := strings.ToUpper(name[:1]) + name[1:]
		var remote ast.Expr
		if presence {
			require(len(parts) == 2, show(row))
			expect(parts[1], "header."+field+" != nil")
			remote = parts[1].(*ast.BinaryExpr).X
			fields = append(fields, "."+name)
		} else {
			require(len(parts) == 4, show(row))
			remote = parts[1]
			expect(parts[2], "func(f *ghosttree.HeaderFields) common.Hash { return f."+field+" }")
			flag, ok := pkg.TypesInfo.Types[parts[3]]
			require(ok && flag.Value != nil && flag.Value.Kind() == constant.Bool, show(row))
			fields = append(fields, fmt.Sprintf("(.%s, %t)", name, constant.BoolVal(flag.Value)))
		}
		expect(remote, "header."+field)
		require(pkg.TypesInfo.TypeOf(remote).String() == "*"+node+"common.Hash", field)
	}
	return "[" + strings.Join(fields, ",\n   ") + "]"
}

func roots(pkg *packages.Package) string {
	s := method(pkg, "block_validator.go", "", "validateTreeRoots", "func(header *types.Header, statedb *state.StateDB) error")
	expect(s[0], "type field struct { name string remote *common.Hash local func(f *ghosttree.HeaderFields) common.Hash lookup bool }")
	exact(s[2:],
		"var carries, lookups bool",
		"for _, f := range fields { if f.remote != nil { carries = true lookups = lookups || f.lookup } }",
		"if !carries { return nil }",
		"local, err := ghosttree.ReadHeaderFields(statedb, header.Number.Uint64())",
		`if err != nil { return fmt.Errorf("invalid tree roots: %w", err) }`,
		`for _, f := range fields {
			if f.lookup && !lookups { continue }
			want := f.local(local)
			if f.remote == nil {
				return fmt.Errorf("invalid %s (remote: missing local: %x)", f.name, want)
			}
			if *f.remote != want {
				return fmt.Errorf("invalid %s (remote: %x local: %x)", f.name, *f.remote, want)
			}
		}`,
		"return nil")
	return table(pkg, s[1], false)
}

func engine(pkg *packages.Package) string {
	s := method(pkg, "consensus.go", "", "checkTreeRootFields", "func(london bool, header *types.Header) error")
	exact(s[1:],
		`for _, f := range fields {
			switch {
			case !london && f.set:
				return fmt.Errorf("%w: tree roots without a base fee", errUnsupportedField)
			case london && !f.set:
				return fmt.Errorf("%w: %s", errMissingTreeRoot, f.name)
			}
		}`,
		"return nil")
	u := method(pkg, "consensus.go", "RandomX", "VerifyUncles", "func(chain consensus.ChainReader, block *types.Block) error")
	exact(u, "if len(block.Uncles()) > 0 { return errUnclesNotAllowed }", "return nil")
	h := method(pkg, "consensus.go", "RandomX", "verifyHeader", "func(chain consensus.ChainHeaderReader, header, parent *types.Header, seal bool, key common.Hash, now uint64) error")
	exact(h[12:14],
		`switch {
		case header.WithdrawalsHash != nil: return fmt.Errorf("%w: withdrawalsHash", errUnsupportedField)
		case header.BlobGasUsed != nil: return fmt.Errorf("%w: blobGasUsed", errUnsupportedField)
		case header.ExcessBlobGas != nil: return fmt.Errorf("%w: excessBlobGas", errUnsupportedField)
		case header.ParentBeaconRoot != nil: return fmt.Errorf("%w: parentBeaconRoot", errUnsupportedField)
		}`,
		"if err := checkTreeRootFields(config.IsEnabled(config.GetEIP1559Transition, header.Number), header); err != nil { return err }")
	return table(pkg, s[0], true)
}

// Exercise the recognizer after parsing and type checking. The altered
// comparisons are valid Go but must no longer have a projection.
func rejectFlip(stmts []ast.Stmt, rules map[string]string, cond *ast.BinaryExpr) {
	require(cond.Op == token.NEQ, "control guard")
	defer func() {
		cond.Op = token.NEQ
		require(strings.Contains(fmt.Sprint(recover()), "unknown or duplicate gate"), "accepted altered guard")
	}()
	cond.Op = token.EQL
	gates(stmts, rules)
}

// The state is read in one block context. The shared pass must supply
// exactly the validated trees that produced the two header roots.
func localFields(tree *packages.Package) {
	exact(method(tree, "headerfields.go", "", "ReadHeaderFields", "func(st StateDB, height uint64) (*HeaderFields, error)"),
		"var ( f HeaderFields err error )",
		"if err = Release.Check(); err != nil { return nil, err }",
		"var trees [2]*treeState",
		"for _, k := range []Kind{Coin, Data} { if trees[k], err = load(Release, st, k); err != nil { return nil, err } }",
		"f.CoinTreeRoot = trees[Coin].frontierRoot(Release, Coin)",
		"f.DataTreeRoot = trees[Data].frontierRoot(Release, Data)",
		"if f.DataMarkerRoot, err = DataMarkerRoot(st); err != nil { return nil, err }",
		"if f.CoinLookupRoot, err = LookupRoot(st, Coin); err != nil { return nil, err }",
		"if f.DataLookupRoot, err = LookupRoot(st, Data); err != nil { return nil, err }",
		"if f.CoinMarkerRoot, err = CoinMarkerRoot(st); err != nil { return nil, err }",
		"lookup, err := readBlockLookup(st, height, trees)",
		"if err != nil { return nil, err }",
		"f.LookupDigest = lookup.Digest()",
		"return &f, nil")
	exact(method(tree, "lookupdigest.go", "", "ReadBlockLookup", "func(st StateDB, height uint64) (*BlockLookup, error)"),
		"if err := Release.Check(); err != nil { return nil, err }",
		"return readBlockLookup(st, height, [2]*treeState{})")
	exact(method(tree, "lookupdigest.go", "", "readBlockLookup", "func(st StateDB, height uint64, trees [2]*treeState) (*BlockLookup, error)"),
		"b := new(BlockLookup)", "var err error",
		"if b.CoinStart, b.CoinTags, err = blockLeaves(Release, st, Coin, height, trees[Coin]); err != nil { return nil, err }",
		"if b.DataStart, b.DataTags, err = blockLeaves(Release, st, Data, height, trees[Data]); err != nil { return nil, err }",
		"if b.CoinMarkers, err = blockMarkers(st, Coin, height); err != nil { return nil, err }",
		"if b.DataMarkers, err = blockMarkers(st, Data, height); err != nil { return nil, err }",
		"return b, nil")
	leaves := method(tree, "lookupdigest.go", "", "blockLeaves", "func(p Params, st StateDB, kind Kind, height uint64, s *treeState) (uint64, []LookupTag, error)")
	expect(leaves[0], "if s == nil { var err error s, err = load(p, st, kind) if err != nil { return 0, nil, err } }")
	expect(leaves[1], "start, changed, err := blockStart(st, leafList(kind), height)")
}

func main() {
	cfg := packages.Config{
		Mode: packages.LoadSyntax, BuildFlags: []string{"-mod=readonly"},
		ParseFile: func(fs *token.FileSet, name string, src []byte) (*ast.File, error) {
			return parser.ParseFile(fs, name, src, parser.SkipObjectResolution)
		},
	}
	pkgs, err := packages.Load(&cfg, "./core", "./consensus/randomx", "./core/ghosttree")
	require(err == nil && len(pkgs) == 3 && packages.PrintErrors(pkgs) == 0, fmt.Sprint(err))
	var core, rx, tree *packages.Package
	for _, pkg := range pkgs {
		switch pkg.PkgPath {
		case node + "core/ghosttree":
			tree = pkg
		case node + "core":
			core = pkg
		case node + "consensus/randomx":
			rx = pkg
		}
	}
	require(core != nil && rx != nil && core.TypesSizes.Sizeof(types.Typ[types.Int]) == 8, "64-bit node")
	require(tree != nil, "missing header reader")
	localFields(tree)
	body := method(core, "block_validator.go", "BlockValidator", "ValidateBody", "func(block *types.Block) error")
	state := method(core, "block_validator.go", "BlockValidator", "ValidateState", "func(block *types.Block, statedb *state.StateDB, receipts types.Receipts, usedGas uint64) error")
	b, s := gates(body, bodyRules), gates(state, stateRules)
	rejectFlip(body, bodyRules, body[4].(*ast.IfStmt).Cond.(*ast.BinaryExpr))
	rejectFlip(state, stateRules, state[5].(*ast.IfStmt).Cond.(*ast.BinaryExpr))

	gas := body[8].(*ast.IfStmt).Body.List[0].(*ast.IfStmt).Init.(*ast.AssignStmt).Rhs[0].(*ast.BinaryExpr)
	unit, ok := constant.Uint64Val(core.TypesInfo.Types[gas.Y].Value)
	require(ok && unit > 0 && core.TypesInfo.TypeOf(gas) == types.Typ[types.Uint64], "gas quotient")
	fmt.Printf(`-- Generated from the typed node by project.go.
import ValidationTypes

namespace Ghost.Validation

def gasPerBlob : Nat := %d

def rootFields : Fields :=
  %s

def presenceOrder : List Field :=
  %s

def randomXUncles (count : Nat) := decide (count > 0)

def supportedBodyFields (b : Body) := b.withdrawalsHash = none ∧ b.blobGas = none

def bodyChecks (b : Body) : List (Option Fault) :=
  %s

def stateChecks (s : Post) : List (Option Fault) :=
  %s

end Ghost.Validation
`, unit, roots(core), engine(rx), b, s)
}
