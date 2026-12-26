// Project the ordinary marker transitions of the node selected by NODE_COMMIT.
// Use only the Go standard library. Parse the selected sources as data.
package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"strings"
)

const revision = "8bb5c9264632e5207af9c805504a4cfaca308ee7"

// Pin the whole files too. In particular, a change outside the projected
// statements, including a new success path, requires reviewing the model.
func read(dir, name, digest string) *ast.File {
	b, err := os.ReadFile(filepath.Join(dir, name))
	if err != nil {
		panic(err)
	}
	if fmt.Sprintf("%x", sha256.Sum256(b)) != digest {
		panic("review the projection for the changed file " + name)
	}
	f, err := parser.ParseFile(token.NewFileSet(), name, b, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	return f
}

func text(n ast.Node) string {
	var b bytes.Buffer
	if err := format.Node(&b, token.NewFileSet(), n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(b.String()), " ")
}

func capture(n ast.Node, pattern string) string {
	m := regexp.MustCompile("^" + pattern + "$").FindStringSubmatch(text(n))
	if len(m) != 2 {
		panic("unexpected expression: " + text(n))
	}
	return m[1]
}

type body []ast.Stmt

func function(f *ast.File, name string) body {
	for _, decl := range f.Decls {
		if fn, ok := decl.(*ast.FuncDecl); ok && fn.Name.Name == name {
			return fn.Body.List
		}
	}
	panic("missing " + name)
}

func (b body) exact(statements ...string) {
	if len(b) != len(statements) {
		panic("unexpected statement count")
	}
	b.contains(statements...)
}

// Match only complete statements at the outermost level, in order.
func (b body) contains(statements ...string) {
	for _, want := range statements {
		for len(b) > 0 && text(b[0]) != want {
			b = b[1:]
		}
		if len(b) == 0 {
			panic("missing statement: " + want)
		}
		b = b[1:]
	}
}

func address(f *ast.File, name string) string {
	for _, decl := range f.Decls {
		group, ok := decl.(*ast.GenDecl)
		if !ok || group.Tok != token.VAR {
			continue
		}
		for _, spec := range group.Specs {
			v := spec.(*ast.ValueSpec)
			if len(v.Names) == 1 && v.Names[0].Name == name {
				return capture(v.Values[0], `common\.HexToAddress\("(0x[0-9a-f]{40})"\)`)
			}
		}
	}
	panic("missing marker account: " + name)
}

// Reject a mismatch between the checked marker and the one consumed in
// the update. On a failed write the update must revert and return an error.
func onSuccess(check, apply body, refusal, height, appended, failure string) string {
	var kind string
	for _, stmt := range check {
		if x, ok := stmt.(*ast.IfStmt); ok && strings.HasPrefix(text(x.Cond), "ghosttree.IsSpent(") {
			if kind != "" || x.Init != nil || x.Else != nil {
				panic("unexpected marker guard")
			}
			body(x.Body.List).exact(refusal)
			kind = capture(x.Cond, `ghosttree\.IsSpent\(st, ghosttree\.(Coin|Data), r\.Marker\)`)
		}
	}
	if kind == "" {
		panic("missing spent marker check")
	}
	apply.contains(
		"snap := st.Snapshot()",
		fmt.Sprintf("if err := ghosttree.MarkSpent(st, ghosttree.%s, %s, r.Marker, %s); err != nil { %s }", kind, height, appended, failure),
		"return nil",
	)
	// Only the last return can report a successful update.
	successes := 0
	ast.Inspect(&ast.BlockStmt{List: apply}, func(n ast.Node) bool {
		if ret, ok := n.(*ast.ReturnStmt); ok && text(ret) == "return nil" {
			successes++
		}
		return true
	})
	if successes != 1 || text(apply[len(apply)-1]) != "return nil" {
		panic("unexpected return in marker update")
	}
	return strings.ToLower(kind) + "Account"
}

func projectReveal(f *ast.File) (string, string) {
	function(f, "ApplyReveal").exact(
		"r, fee, err := checkReveal(st, env, verifier, envelope, transferDecodedProof)",
		"if err != nil { return err }",
		"return applyCheckedReveal(st, env, r, fee)",
	)
	function(f, "CheckReveal").exact("return checkReveal(st, env, verifier, envelope, keepDecodedProof)")
	function(f, "checkReveal").contains(
		"r, fee, _, err := CheckRevealWithoutProof(st, env, envelope)",
		"if err != nil { return nil, Fee{}, err }",
		"return r, fee, nil",
	)
	function(f, "CheckRevealWithoutProof").contains(
		"r, err := DecodeReveal(envelope)",
		"fee, kind, err := checkRevealFields(st, env, r)",
		"if err != nil { return nil, Fee{}, kind, err }",
		"return r, fee, RevealPassed, nil",
	)
	update := function(f, "applyCheckedReveal")
	update.contains("fail := func(err error) error { st.RevertToSnapshot(snap) return err }")
	coin := onSuccess(function(f, "checkRevealFields"), update,
		`return Fee{}, RevealState, fmt.Errorf("%w: %x", ErrRevealMarker, r.Marker)`, "height", "appended",
		`return fail(fmt.Errorf("%w: %w", ErrRevealMarker, err))`)

	function(f, "CheckDataReveal").exact(
		"r, purpose, _, err := checkDataReveal(st, env, verifier, envelope, keepDecodedProof)",
		"return r, purpose, err",
	)
	dataCheck := function(f, "checkDataReveal")
	dataCheck.contains(
		"r, err := DecodeDataReveal(envelope)",
		"purpose, err := r.purpose()",
		"if err != nil { return nil, 0, Fee{}, err }",
		"return r, purpose, fee, nil",
	)
	purpose := function(f, "purpose")
	sw := purpose[len(purpose)-1].(*ast.SwitchStmt)
	if text(sw.Body.List[0]) != "case PurposeReveal, PurposeRevoke: return p, nil" {
		panic("review the two data purposes")
	}
	dataApply := function(f, "ApplyDataReveal")
	dataApply.contains("r, purpose, fee, err := checkDataReveal(st, env, verifier, envelope, transferDecodedProof)",
		"if err != nil { return err }")
	data := onSuccess(dataCheck, dataApply,
		`return nil, 0, Fee{}, fmt.Errorf("%w: %x", ErrDataRevealMarker, r.Marker)`, "env.Header.Number.Uint64()", "ghosttree.NoGlobalPosition",
		`st.RevertToSnapshot(snap) return fmt.Errorf("%w: %w", ErrDataRevealMarker, err)`)
	return coin, data
}

func main() {
	if (len(os.Args) < 4 || len(os.Args) > 8) || os.Args[1] != revision {
		panic("review the spend projection for the selected node revision")
	}
	dir := os.Args[2]
	tree := read(dir, "core/ghosttree/tree.go", "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae")
	markers := read(dir, "core/ghosttree/markerset.go", "7327603487eb91d73ba91b8a0ed6d7d48eb0f1bd2cbecfa6ef3586e49a440aec")
	reveal := read(dir, "core/ghostpriv/reveal.go", "737b7ad9d7050d0bfdb645d8c7396c31205bb69efa0813c855f1cc49e2aefc50")
	accounts := read(dir, "params/ghost/treeaccounts.go", "69466b2b47372e3d985b611ef03939086f36959d596433ca2094650ea5451922")

	if len(os.Args) == 8 {
		projectFrontier(tree, os.Args[7])
		projectRestore(read(dir, "core/ghosttree/restore.go", "50025e0f6ccdfa6d99e21afa7560ff20a81d5092816041a45a0c44b6d18fcada"))
	}
	coin, data := projectReveal(reveal)
	projectWire(dir, reveal, tree, markers, os.Args[3])
	if len(os.Args) >= 5 {
		projectBranch(dir, reveal, tree, os.Args[4])
	}
	if len(os.Args) >= 6 {
		projectJournal(dir, reveal, tree, accounts, markers, os.Args[5])
	}
	if len(os.Args) >= 7 {
		projectPosition(dir, os.Args[6])
	}
	function(tree, "valid").exact("return k == Coin || k == Data")
	function(tree, "MarkerAccount").exact(
		"if kind == Data { return ghost.DataMarkerAccount }",
		"return ghost.CoinMarkerAccount",
	)
	function(tree, "Slot").exact("var h common.Hash", "binary.BigEndian.PutUint64(h[24:], i)", "return h")
	function(tree, "word").exact("return Slot(v)")
	isSpent := function(tree, "IsSpent")
	isSpent[:1].exact("if !kind.valid() { return true }")
	readTest := capture(isSpent[1], `return st\.GetState\(MarkerAccount\(kind\), marker\) (==|!=) \(common\.Hash\{\}\)`)
	zeroTest := capture(function(markers, "planMarker")[0], `if marker (==|!=) \(common\.Hash\{\}\) \{ return 0, ErrZeroMarker \}`)

	write := function(tree, "MarkSpent")
	value := capture(write[9], `st\.SetState\(addr, marker, word\(([0-9]+)\)\)`)
	write.exact(
		"if !kind.valid() { return ErrUnknownKind }",
		"if height == math.MaxUint64 { return ErrBlockHeight }",
		"if IsSpent(st, kind, marker) { return ErrMarkerSpent }",
		"if kind == Data { appended = 0 }",
		"set := newISet(markerSpec(kind), st)",
		"pos, err := planMarker(set, marker, appended)",
		"if err != nil { return err }",
		"addr := MarkerAccount(kind)",
		"ensureAccount(st, addr)",
		"st.SetState(addr, marker, word("+value+"))",
		"noteBlockStart(st, markerList(kind), height, pos)",
		"set.commit()",
		"return nil",
	)
	test := map[string]string{"==": "=", "!=": "≠"}
	fmt.Printf(projection, address(accounts, "CoinMarkerAccount"), address(accounts, "DataMarkerAccount"),
		coin, data, data, test[readTest], test[zeroTest], value)
}

const projection = `/- Projected by project-spend.go from the pinned ordinary reveal paths. -/
namespace Ghost.Spend

abbrev Address := BitVec 160
abbrev Word := BitVec 256
abbrev Slot := Address × Word
abbrev Store := Slot → Word

def coinAccount : Address := %s
def dataAccount : Address := %s

inductive Action where
  | coin
  | release
  | revoke

def account : Action → Address
  | .coin => %s
  | .release => %s
  | .revoke => %s

def markSpent (s : Store) (slot : Slot) : Option Store :=
  if s slot %s 0 then none
  else if slot.2 %s 0 then none
  else some (fun p => if p = slot then %s else s p)

end Ghost.Spend
`
