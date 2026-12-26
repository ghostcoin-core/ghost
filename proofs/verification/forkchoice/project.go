// Project the ordinary proof-of-work branch in ReorgNeeded. Require the
// excluded terminal and artificial-finality guards in the selected profile.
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

func text(n ast.Node) string {
	var out bytes.Buffer
	if err := format.Node(&out, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(out.String()), " ")
}

func need(n ast.Node, want string) {
	if got := text(n); got != want {
		panic(fmt.Sprintf("review fork choice %q, wanted %q", got, want))
	}
}

func body(path, name string, size int) []ast.Stmt {
	file, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	var found []ast.Stmt
	for _, d := range file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if ok && fn.Name.Name == name {
			if found != nil || fn.Body == nil || len(fn.Body.List) != size {
				panic("review fork choice " + name)
			}
			if name == "ReorgNeeded" {
				need(fn.Recv.List[0].Type, "*ForkChoice")
				need(fn.Type, "func(current *types.Header, extern *types.Header) (bool, error)")
			}
			found = fn.Body.List
		}
	}
	if found == nil {
		panic("review fork choice missing " + name)
	}
	return found
}

func branch(s ast.Stmt, size int, hasElse bool) *ast.IfStmt {
	test, ok := s.(*ast.IfStmt)
	if !ok || test.Init != nil || len(test.Body.List) != size || (test.Else != nil) != hasElse {
		panic("review fork choice branch")
	}
	return test
}

// Restrict the emitted guard language to the three numeric comparisons.
// Unexpected structure is a review failure, never a default decision.
func comparison(expr ast.Expr, left, right string, allowed ...token.Token) string {
	b, ok := expr.(*ast.BinaryExpr)
	if !ok {
		panic("review fork choice comparison")
	}
	need(b.X, left)
	need(b.Y, right)
	for _, op := range allowed {
		if op == b.Op {
			return op.String()
		}
	}
	panic("review fork choice operator")
}

func score(stmt ast.Stmt, name string, ops ...token.Token) string {
	a, ok := stmt.(*ast.AssignStmt)
	if !ok || a.Tok != token.DEFINE || len(a.Lhs) != 1 || len(a.Rhs) != 1 {
		panic("review fork choice assignment")
	}
	need(a.Lhs[0], name)
	return comparison(a.Rhs[0], "externTd.Cmp(localTD)", "0", ops...)
}

func main() {
	profile := body(os.Args[2], "CheckProfile", 14)
	need(profile[1], "set := func(transitions ...*uint64) bool { for _, t := range transitions { if t != nil { return true } } return false }")
	need(profile[2], `if c.GetEthashTerminalTotalDifficulty() != nil || c.GetEthashTerminalTotalDifficultyPassed() { off = append(off, "the proof-of-stake transition (terminalTotalDifficulty)") }`)
	need(profile[3], `if set(c.GetECBP1100Transition()) { off = append(off, "ECBP-1100 artificial finality") }`)
	need(profile[12], `if len(off) > 0 { return fmt.Errorf("%w: %s", ErrNotGhostProfile, strings.Join(off, ", ")) }`)
	need(profile[13], "return nil")
	b := body(os.Args[1], "ReorgNeeded", 13)
	need(b[0], "var ( localTD = f.chain.GetTd(current.Hash(), current.Number.Uint64()) externTd = f.chain.GetTd(extern.Hash(), extern.Number.Uint64()) )")
	need(b[1], `if localTD == nil || externTd == nil { return false, errors.New("missing td") }`)
	need(b[2], "if ttd := f.chain.Config().GetEthashTerminalTotalDifficulty(); ttd != nil && ttd.Cmp(externTd) <= 0 { return true, nil }")
	more := score(b[3], "reorg", token.GTR, token.LSS)
	tie := score(b[4], "tie", token.EQL)
	cond := branch(b[5], 2, false)
	need(cond.Cond, "tie")
	need(cond.Body.List[0], "externNum, localNum := extern.Number.Uint64(), current.Number.Uint64()")
	lower := branch(cond.Body.List[1], 1, true)
	shorter := comparison(lower.Cond, "externNum", "localNum", token.LSS, token.GTR, token.LEQ, token.GEQ)
	need(lower.Body.List[0], "reorg = true")
	equal := branch(lower.Else, 3, false)
	same := comparison(equal.Cond, "externNum", "localNum", token.EQL, token.NEQ)
	need(equal.Body.List[0], "var currentPreserve, externPreserve bool")
	need(equal.Body.List[1], "if f.preserve != nil { currentPreserve, externPreserve = f.preserve(current), f.preserve(extern) }")
	need(equal.Body.List[2], "reorg = !currentPreserve && (externPreserve || f.rand.Float64() < 0.5)")
	need(b[6], "if !reorg { return reorg, nil }")
	need(b[7], "if bc, ok := f.chain.(*BlockChain); ok { if !bc.IsArtificialFinalityEnabled() { return reorg, nil } }")
	need(b[8], "if !f.chain.Config().IsEnabled(f.chain.Config().GetECBP1100Transition, current.Number) { return reorg, nil }")
	fmt.Printf(`-- Projected from the selected proof-of-work profile by project.go.
import ChoiceSpec

namespace Ghost.Choice

def nodeChoice (x : Race) : Answer :=
  match x.current, x.candidate with
  | some a, some b =>
    if b %s a then
      if x.nextHeight %s x.height then {pick := some true}
      else if x.nextHeight %s x.height then
        let (old, new) := keep x
        ⟨some (!old && (new || x.draw)), x.retain.isSome, !old && !new⟩
      else {pick := some false}
    else {pick := some (decide (b %s a))}
  | _, _ => {pick := none}

end Ghost.Choice
`, tie, shorter, same, more)
}
