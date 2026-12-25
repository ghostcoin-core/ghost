// Generate the publication decisions from the selected node. The state
// writer and fork choice are calls with observed results.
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
	"strings"

	"golang.org/x/tools/go/packages"
)

const core = "github.com/ethereum/go-ethereum/core"

func require(ok bool, detail string) {
	if !ok {
		panic("review publication projection: " + detail)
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

func exact(stmts []ast.Stmt, texts ...string) {
	require(len(stmts) == len(texts), "statement count")
	for i, text := range texts {
		expect(stmts[i], text)
	}
}

func method(pkg *packages.Package, name, signature string) []ast.Stmt {
	for _, file := range pkg.Syntax {
		if filepath.Base(pkg.Fset.Position(file.Pos()).Filename) != "blockchain.go" {
			continue
		}
		for _, d := range file.Decls {
			fn, ok := d.(*ast.FuncDecl)
			if !ok || fn.Name.Name != name {
				continue
			}
			expect(fn.Type, signature)
			receiver := pkg.TypesInfo.Defs[fn.Name].Type().(*types.Signature).Recv()
			require(receiver.Type().String() == "*"+core+".BlockChain", name)
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.IfStmt:
					typ := pkg.TypesInfo.TypeOf(x.Cond).Underlying().(*types.Basic)
					require(typ.Info()&types.IsBoolean != 0, show(x))
				case *ast.CallExpr:
					if s, ok := x.Fun.(*ast.SelectorExpr); ok {
						obj, ok := pkg.TypesInfo.Uses[s.Sel].(*types.Func)
						require(ok, show(s))
						if sel := pkg.TypesInfo.Selections[s]; sel != nil {
							require(sel.Kind() == types.MethodVal && sel.Obj() == obj, show(s))
							if s.Sel.Name == "Send" {
								require(obj.Pkg().Path() == "github.com/ethereum/go-ethereum/event", show(s))
							}
						}
					}
				}
				return true
			})
			return fn.Body.List
		}
	}
	panic("missing " + name)
}

// Compile the success suffix recursively. Every send includes its concrete
// Go payload. Conditional branches and statement order come from the AST.
func actions(stmts []ast.Stmt) string {
	if len(stmts) == 0 {
		return "[]"
	}
	var terms []string
	for _, s := range stmts {
		if branch, ok := s.(*ast.IfStmt); ok {
			require(branch.Init == nil, show(branch))
			guard := map[string]string{
				"status == CanonStatTy": "status = .canonical",
				"len(logs) > 0":         "x.logs.length > 0",
				"emitHeadEvent":         "x.emitHeadEvent",
			}[show(branch.Cond)]
			require(guard != "", "unsupported guard "+show(branch.Cond))
			var otherwise []ast.Stmt
			if branch.Else != nil {
				otherwise = branch.Else.(*ast.BlockStmt).List
			}
			terms = append(terms, fmt.Sprintf("(if %s then %s else %s)",
				guard, actions(branch.Body.List), actions(otherwise)))
			continue
		}
		action := map[string]string{
			"bc.writeHeadBlock(block)":                                                    "writeHead x.block",
			"bc.futureBlocks.Remove(block.Hash())":                                        "evict x.hash",
			"bc.chainFeed.Send(ChainEvent{Block: block, Hash: block.Hash(), Logs: logs})": "send (.chain x.block x.hash x.logs)",
			"bc.logsFeed.Send(logs)":                                                      "send (.logs x.logs)",
			"bc.chainHeadFeed.Send(ChainHeadEvent{Block: block})":                         "send (.head x.block)",
			"bc.chainSideFeed.Send(ChainSideEvent{Block: block})":                         "send (.side x.block)",
		}[show(s)]
		require(action != "", "unsupported action "+show(s))
		terms = append(terms, "[Action."+action+"]")
	}
	return strings.Join(terms, " ++\n    ")
}

func status(s ast.Stmt) string {
	value := map[string]string{"status = CanonStatTy": ".canonical", "status = SideStatTy": ".side"}[show(s)]
	require(value != "", show(s))
	return value
}

func code(pkg *packages.Package, name string) uint64 {
	obj := pkg.Types.Scope().Lookup(name).(*types.Const)
	v, ok := constant.Uint64Val(obj.Val())
	require(ok && obj.Type().String() == core+".WriteStatus", name)
	return v
}

func threshold(pkg *packages.Package, loop ast.Stmt, index int) uint64 {
	cond := loop.(*ast.ForStmt).Body.List[index].(*ast.IfStmt).Cond.(*ast.BinaryExpr)
	n, ok := constant.Uint64Val(pkg.TypesInfo.Types[cond.Y].Value)
	require(ok && cond.Op == token.GTR, "batch limit")
	return n
}

// The ancestry walk supplies oldChain and newChain. Its early errors precede
// all publication. Check the exact rewrite and notification loops, including
// their direction, exclusion of newChain[0], flush test and residual sends.
func reorganize(pkg *packages.Package) uint64 {
	s := method(pkg, "reorg", "func(oldHead *types.Header, newHead *types.Block) error")
	require(len(s) == 24, "reorg length")
	for i, stmt := range s {
		ast.Inspect(stmt, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.ReturnStmt:
				require(i < 9 || i == 23, "late reorg error")
			case *ast.SelectorExpr:
				if x.Sel.Name == "Send" || x.Sel.Name == "writeHeadBlock" {
					require(i == 10 || (17 <= i && i <= 22), "unmodeled reorg effect")
				}
			}
			return true
		})
	}
	expect(s[10], `for i := len(newChain) - 1; i >= 1; i-- {
		bc.writeHeadBlock(newChain[i])
		for _, tx := range newChain[i].Transactions() { addedTxs = append(addedTxs, tx.Hash()) }
	}`)
	limit := threshold(pkg, s[18], 2)
	require(limit == threshold(pkg, s[21], 1), "distinct flush limits")
	exact(s[17:],
		"var deletedLogs []*types.Log",
		fmt.Sprintf(`for i := len(oldChain) - 1; i >= 0; i-- {
			bc.chainSideFeed.Send(ChainSideEvent{Block: oldChain[i]})
			if logs := bc.collectLogs(oldChain[i], true); len(logs) > 0 {
				deletedLogs = append(deletedLogs, logs...)
			}
			if len(deletedLogs) > %d {
				bc.rmLogsFeed.Send(RemovedLogsEvent{deletedLogs})
				deletedLogs = nil
			}
		}`, limit),
		"if len(deletedLogs) > 0 { bc.rmLogsFeed.Send(RemovedLogsEvent{deletedLogs}) }",
		"var rebirthLogs []*types.Log",
		fmt.Sprintf(`for i := len(newChain) - 1; i >= 1; i-- {
			if logs := bc.collectLogs(newChain[i], false); len(logs) > 0 {
				rebirthLogs = append(rebirthLogs, logs...)
			}
			if len(rebirthLogs) > %d {
				bc.logsFeed.Send(rebirthLogs)
				rebirthLogs = nil
			}
		}`, limit),
		"if len(rebirthLogs) > 0 { bc.logsFeed.Send(rebirthLogs) }",
		"return nil")
	return limit
}

func rejectChange(conditional *ast.IfStmt, op token.Token) {
	test := conditional.Cond.(*ast.BinaryExpr)
	old := test.Op
	defer func() {
		test.Op = old
		require(strings.Contains(fmt.Sprint(recover()), "unsupported guard"), "accepted changed guard")
	}()
	test.Op = op
	actions([]ast.Stmt{conditional})
}

func main() {
	cfg := packages.Config{
		Mode: packages.LoadSyntax, BuildFlags: []string{"-mod=readonly"},
		ParseFile: func(fs *token.FileSet, name string, src []byte) (*ast.File, error) {
			return parser.ParseFile(fs, name, src, parser.SkipObjectResolution)
		},
	}
	pkgs, err := packages.Load(&cfg, "./core")
	require(err == nil && len(pkgs) == 1 && packages.PrintErrors(pkgs) == 0, fmt.Sprint(err))
	pkg := pkgs[0]
	require(pkg.PkgPath == core, pkg.PkgPath)
	const signature = "func(block *types.Block, receipts []*types.Receipt, logs []*types.Log, state *state.StateDB, emitHeadEvent bool) (status WriteStatus, err error)"
	exact(method(pkg, "WriteBlockAndSetHead", signature),
		"if !bc.chainmu.TryLock() { return NonStatTy, errChainStopped }",
		"defer bc.chainmu.Unlock()",
		"return bc.writeBlockAndSetHead(block, receipts, logs, state, emitHeadEvent)")
	s := method(pkg, "writeBlockAndSetHead", signature)
	require(len(s) == 9, "internal statement count")
	exact(s[:4],
		"if err := bc.writeBlockWithState(block, receipts, state); err != nil { return NonStatTy, err }",
		"currentBlock := bc.CurrentBlock()",
		"reorg, err := bc.forker.ReorgNeeded(currentBlock, block.Header())",
		"if err != nil { return NonStatTy, err }")
	choice := s[4].(*ast.IfStmt)
	yes, no := choice.Body.List, choice.Else.(*ast.BlockStmt).List
	require(choice.Init == nil && len(yes) == 2 && len(no) == 1, "choice")
	expect(choice.Cond, "reorg")
	expect(yes[0], `if block.ParentHash() != currentBlock.Hash() {
		if err := bc.reorg(currentBlock, block); err != nil { return NonStatTy, err }
	}`)
	expect(s[8], "return status, nil")
	suffix := actions(s[5:8])
	rejectChange(s[5].(*ast.IfStmt), token.NEQ)
	rejectChange(s[7].(*ast.IfStmt).Body.List[1].(*ast.IfStmt), token.GEQ)

	fmt.Printf(`-- Generated by project.go from the typed publication gates.
import PublicationTypes

namespace Ghost.Publication

def statusCode : Status → Nat
  | .non => %d
  | .canonical => %d
  | .side => %d

def flushLimit : Nat := %d

def reorgActions (x : Input) : List Action :=
  x.prior.reverse.map (fun b => Action.writeHead b.block) ++
  (notify flushLimit .dropped [] x.oldChain.reverse ++
   notify flushLimit .replayed [] x.prior.reverse).map Action.send

def finish (x : Input) (status : Status) : Outcome :=
  ⟨status, none, [Action.mark status] ++
    %s⟩

def selectedResult (x : Input) : Outcome :=
  if x.selected then
    let next := finish x %s
    if x.parent ≠ x.current then
      attempt (.reorg x.current x.block) (x.reorgError.map Failure.reorg)
        (prepend (reorgActions x) next)
    else next
  else finish x %s

def writeBlockAndSetHead (x : Input) : Outcome :=
  attempt (.store x.block) (x.writeError.map Failure.write) <|
    prepend [.current x.current] <|
      attempt (.select x.current x.hash) (x.choiceError.map Failure.choice) (selectedResult x)

def WriteBlockAndSetHead (acquired : Bool) (x : Input) : Outcome :=
  if acquired then withUnlock (writeBlockAndSetHead x)
  else ⟨.non, some .stopped, [.tryLock]⟩

end Ghost.Publication
`, code(pkg, "NonStatTy"), code(pkg, "CanonStatTy"), code(pkg, "SideStatTy"),
		reorganize(pkg), suffix, status(yes[1]), status(no[0]))
}
