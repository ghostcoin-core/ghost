// Extract the StateDB snapshot controls and observable journal replay.
// Only the reviewed Go subset has a translation. Storage and access-list
// representations are abstracted at the getter/setter boundary.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
)

var files = token.NewFileSet()
var functions = map[string]*ast.FuncDecl{}

func parse(path string, stdlib bool) {
	f, err := parser.ParseFile(files, path, nil, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok {
			continue
		}
		key := fn.Name.Name
		if stdlib {
			if key != "Search" || fn.Recv != nil {
				continue
			}
			key = "sort.Search"
		} else if fn.Recv != nil {
			key = strings.TrimPrefix(spell(fn.Recv.List[0].Type), "*") + "." + key
		}
		if functions[key] != nil {
			panic("duplicate function " + key)
		}
		functions[key] = fn
	}
}

func spell(n ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, files, n); err != nil {
		panic(err)
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func expect(n ast.Node, want string) {
	if got := spell(n); got != want {
		panic(fmt.Sprintf("expected %q, got %q", want, got))
	}
}

func body(name string, count int) []ast.Stmt {
	fn := functions[name]
	if fn == nil || len(fn.Body.List) != count {
		panic("unexpected body of " + name)
	}
	return fn.Body.List
}

// The left-hand side is as significant as the expression on the right.
func rhs(s ast.Stmt, lhs string, tok token.Token) ast.Expr {
	a := s.(*ast.AssignStmt)
	if len(a.Lhs) != 1 || len(a.Rhs) != 1 || a.Tok != tok {
		panic("unexpected assignment: " + spell(s))
	}
	expect(a.Lhs[0], lhs)
	return a.Rhs[0]
}

func expression(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.Ident:
		switch x.Name {
		case "s", "j", "idx", "id", "revid", "snapshot", "entry", "i", "h", "n":
			return x.Name
		}
	case *ast.BasicLit:
		if x.Kind == token.INT && (x.Value == "0" || x.Value == "1") {
			return x.Value
		}
	case *ast.SelectorExpr:
		switch x.Sel.Name {
		case "nextRevisionId", "validRevisions", "id", "journalIndex", "entries", "journal":
			return expression(x.X) + "." + x.Sel.Name
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			return "!(" + expression(x.X) + ")"
		}
	case *ast.BinaryExpr:
		l, r := expression(x.X), expression(x.Y)
		switch x.Op {
		case token.ADD, token.EQL, token.NEQ, token.LOR, token.LAND:
			return "(" + l + " " + x.Op.String() + " " + r + ")"
		case token.GEQ, token.GTR, token.LEQ, token.LSS:
			return "decide (" + l + " " + x.Op.String() + " " + r + ")"
		}
	case *ast.IndexExpr:
		expect(x.X, "s.validRevisions")
		// sort.Search uses an in-range index. The equality check short
		// circuits when idx == len, so the fallback value is unobserved.
		return "(s.validRevisions[" + expression(x.Index) + "]?.getD default)"
	case *ast.SliceExpr:
		if x.Low == nil && x.High != nil && !x.Slice3 {
			return expression(x.X) + ".take " + expression(x.High)
		}
	case *ast.CompositeLit:
		if spell(x.Type) == "revision" && len(x.Elts) == 2 {
			return "⟨" + expression(x.Elts[0]) + ", " + expression(x.Elts[1]) + "⟩"
		}
	case *ast.CallExpr:
		if x.Ellipsis.IsValid() {
			break
		}
		switch spell(x.Fun) {
		case "s.journal.length":
			expect(x, "s.journal.length()")
			return "s.journal.entries.length"
		case "len", "f":
			if len(x.Args) == 1 {
				if spell(x.Fun) == "f" {
					return "f " + expression(x.Args[0])
				}
				return expression(x.Args[0]) + ".length"
			}
		case "append":
			if len(x.Args) == 2 {
				return expression(x.Args[0]) + " ++ [" + expression(x.Args[1]) + "]"
			}
		case "sort.Search":
			if len(x.Args) == 2 {
				pred := x.Args[1].(*ast.FuncLit)
				expect(pred.Type, "func(i int) bool")
				if len(pred.Body.List) == 1 {
					return "search " + expression(x.Args[0]) + " fun i => " + result(pred.Body.List[0])
				}
			}
		}
	}
	panic("unsupported expression: " + spell(e))
}

func result(stmt ast.Stmt) string {
	r := stmt.(*ast.ReturnStmt)
	if len(r.Results) != 1 {
		panic("unexpected return value")
	}
	return expression(r.Results[0])
}

func binarySearch() {
	ss := body("sort.Search", 3)
	expect(ss[0], "i, j := 0, n")
	loop := ss[1].(*ast.ForStmt)
	if loop.Init != nil || loop.Post != nil || len(loop.Body.List) != 2 {
		panic("unsupported search loop")
	}
	expect(loop.Cond, "i < j")
	// For nonnegative int indices the unsigned midpoint is floor((i+j)/2).
	expect(loop.Body.List[0], "h := int(uint(i+j) >> 1)")
	branch := loop.Body.List[1].(*ast.IfStmt)
	other := branch.Else.(*ast.BlockStmt)
	if branch.Init != nil || len(branch.Body.List) != 1 || len(other.List) != 1 {
		panic("unsupported search branch")
	}
	right := expression(rhs(branch.Body.List[0], "i", token.ASSIGN))
	left := expression(rhs(other.List[0], "j", token.ASSIGN))
	fmt.Printf("-- sort.Search. The initial interval length bounds the number of iterations.\n"+
		"def bisect (f : Nat → Bool) : Nat → Nat → Nat → Nat\n"+
		"  | 0, i, _ => i\n"+
		"  | fuel + 1, i, j =>\n"+
		"    if i < j then\n"+
		"      let h := (i + j) / 2\n"+
		"      if %s then bisect f fuel %s j else bisect f fuel i %s\n"+
		"    else %s\n\n"+
		"def search (n : Nat) (f : Nat → Bool) := bisect f n 0 n\n\n",
		expression(branch.Cond), right, left, result(ss[2]))
}

func snapshots() {
	ss := body("StateDB.Snapshot", 4)
	id := expression(rhs(ss[0], "id", token.DEFINE))
	expect(ss[1], "s.nextRevisionId++")
	add := expression(rhs(ss[2], "s.validRevisions", token.ASSIGN))
	fmt.Printf("def snapshot (s : Database) : Nat × Database :=\n"+
		"  let id := %s\n"+
		"  let s := { s with nextRevisionId := s.nextRevisionId + 1 }\n"+
		"  (%s, { s with validRevisions := %s })\n\n", id, result(ss[3]), add)

	ss = body("StateDB.RevertToSnapshot", 5)
	search := expression(rhs(ss[0], "idx", token.DEFINE))
	test := ss[1].(*ast.IfStmt)
	if test.Init != nil || test.Else != nil || len(test.Body.List) != 1 {
		panic("changed invalid revision branch")
	}
	expect(test.Body.List[0], `panic(fmt.Errorf("revision id %v cannot be reverted", revid))`)
	k := expression(rhs(ss[2], "snapshot", token.DEFINE))
	expect(ss[3], "s.journal.revert(s, snapshot)")
	keep := expression(rhs(ss[4], "s.validRevisions", token.ASSIGN))
	fmt.Printf("-- none represents the Go panic on an invalid revision.\n"+
		"def revert (s : Database) (revid : Nat) : Option Database :=\n"+
		"  let idx := %s\n"+
		"  if %s then none else\n"+
		"  let snapshot := %s\n"+
		"  some { s with journal := rewind s.journal snapshot, validRevisions := %s }\n\n",
		search, expression(test.Cond), k, keep)
	ss = body("StateDB.clearJournalAndRefund", 2)
	expect(ss[0], "if len(s.journal.entries) > 0 { s.journal = newJournal() s.refund = 0 }")
	keep = expression(rhs(ss[1], "s.validRevisions", token.ASSIGN))
	fmt.Printf("def clear (s : Database) : Database :=\n"+
		"  let j := s.journal\n"+
		"  let next := if j.entries.length > 0 then\n"+
		"      { ledger := { view := { j.ledger.view with refund := 0 } } : Journal }\n"+
		"    else j\n"+
		"  { s with journal := next, validRevisions := %s }\n\n", keep)
}

// For each undo variant, match the ordered observable setter calls, including
// their arguments. The only omitted writes are to unobserved cache metadata.
type effect struct {
	binders string
	goBody  string
	lean    string
}

var effects = map[string]effect{
	"createObjectChange":         {"a", "delete(s.stateObjects, *ch.account) delete(s.stateObjectsDirty, *ch.account)", "v.set a none"},
	"resetObjectChange":          {"a old", "s.setStateObject(ch.prev)", "v.set a (some old)"},
	"selfDestructChange":         {"a flag amount", "obj := s.getStateObject(*ch.account) if obj != nil { obj.selfDestructed = ch.prev obj.setBalance(ch.prevbalance) }", "v.modify a fun o => { o with destroyed := flag, balance := amount }"},
	"balanceChange":              {"a x", "s.getStateObject(*ch.account).setBalance(ch.prev)", "v.modify a fun o => { o with balance := x }"},
	"nonceChange":                {"a x", "s.getStateObject(*ch.account).setNonce(ch.prev)", "v.modify a fun o => { o with nonce := x }"},
	"storageChange":              {"a k x", "s.getStateObject(*ch.account).setState(ch.key, ch.prevalue)", "v.modify a fun o => { o with storage := put o.storage k x }"},
	"codeChange":                 {"a x", "s.getStateObject(*ch.account).setCode(common.BytesToHash(ch.prevhash), ch.prevcode)", "v.modify a fun o => { o with code := x }"},
	"refundChange":               {"x", "s.refund = ch.prev", "{ v with refund := x }"},
	"addLogChange":               {"tx", "logs := s.logs[ch.txhash] if len(logs) == 1 { delete(s.logs, ch.txhash) } else { s.logs[ch.txhash] = logs[:len(logs)-1] } s.logSize--", "{ v with logs := put v.logs tx (v.logs tx).dropLast, logSize := v.logSize - 1 }"},
	"addPreimageChange":          {"k", "delete(s.preimages, ch.hash)", "{ v with preimages := put v.preimages k none }"},
	"touchChange":                {"_", "", "v"},
	"accessListAddAccountChange": {"a", "s.accessList.DeleteAddress(*ch.address)", "{ v with warm := put v.warm a false }"},
	"accessListAddSlotChange":    {"a k", "s.accessList.DeleteSlot(*ch.address, *ch.slot)", "{ v with slots := put v.slots (a, k) false }"},
	"transientStorageChange":     {"a k x", "s.setTransientState(*ch.account, ch.key, ch.prevalue)", "{ v with transient := put v.transient (a, k) x }"},
}

// Match every direct producer of an undo entry in the pinned files, in
// source order within each method. In particular prevalues must come
// from the previous view. Higher-level write routing is not translated.
func appendSources() {
	want := map[string][]string{
		"StateDB.AddAddressToAccessList": {"accessListAddAccountChange{&addr}"},
		"StateDB.AddSlotToAccessList":    {"accessListAddAccountChange{&addr}", "accessListAddSlotChange{ address: &addr, slot: &slot, }"},
		"StateDB.AddLog":                 {"addLogChange{txhash: s.thash}"},
		"StateDB.AddPreimage":            {"addPreimageChange{hash: hash}"},
		"StateDB.AddRefund":              {"refundChange{prev: s.refund}"},
		"StateDB.SubRefund":              {"refundChange{prev: s.refund}"},
		"StateDB.SelfDestruct":           {"selfDestructChange{ account: &addr, prev: stateObject.selfDestructed, prevbalance: new(uint256.Int).Set(stateObject.Balance()), }"},
		"StateDB.SetTransientState":      {"transientStorageChange{ account: &addr, key: key, prevalue: prev, }"},
		"StateDB.createObject": {"createObjectChange{account: &addr}",
			"resetObjectChange{ account: &addr, prev: prev, prevdestruct: prevdestruct, prevAccount: s.accounts[prev.addrHash], prevStorage: s.storages[prev.addrHash], prevAccountOriginExist: ok, prevAccountOrigin: prevAccount, prevStorageOrigin: s.storagesOrigin[prev.address], }"},
		"stateObject.SetBalance": {"balanceChange{ account: &s.address, prev: new(uint256.Int).Set(s.data.Balance), }"},
		"stateObject.SetCode":    {"codeChange{ account: &s.address, prevhash: s.CodeHash(), prevcode: prevcode, }"},
		"stateObject.SetNonce":   {"nonceChange{ account: &s.address, prev: s.data.Nonce, }"},
		"stateObject.SetState":   {"storageChange{ account: &s.address, key: key, prevalue: prev, }"},
		"stateObject.touch":      {"touchChange{ account: &s.address, }"},
	}
	expect(body("stateObject.SetState", 4)[0], "prev := s.GetState(key)")
	expect(body("StateDB.SetTransientState", 4)[0], "prev := s.GetTransientState(addr, key)")
	expect(body("stateObject.SetCode", 3)[0], "prevcode := s.Code()")
	for name, fn := range functions {
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			x, ok := n.(*ast.CallExpr)
			if !ok || !strings.HasSuffix(spell(x.Fun), ".journal.append") {
				return true
			}
			if len(x.Args) != 1 || len(want[name]) == 0 || spell(x.Args[0]) != want[name][0] {
				panic("changed entry source in " + name)
			}
			want[name] = want[name][1:]
			return false
		})
	}
	for name, entries := range want {
		if len(entries) > 0 {
			panic("missing entry source in " + name)
		}
	}
}

func entries() {
	var names []string
	for key := range functions {
		name, ok := strings.CutSuffix(key, ".dirtied")
		if ok {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	if len(names) != len(effects) {
		panic("changed journal entry inventory")
	}
	fmt.Println("def dirtied : Entry → Option Nat")
	for _, name := range names {
		e, ok := effects[name]
		if !ok {
			panic("unknown journal entry " + name)
		}
		args := strings.Fields(e.binders)
		for i := range args {
			args[i] = "_"
		}
		address := "none"
		switch spell(body(name+".dirtied", 1)[0]) {
		case "return ch.account":
			args[0], address = "a", "some a"
		case "return nil":
		default:
			panic("changed dirty address mapping for " + name)
		}
		fmt.Printf("  | .%s %s => %s\n", name, strings.Join(args, " "), address)
	}
	fmt.Println("\ndef undo (v : View) : Entry → View")
	for _, name := range names {
		e := effects[name]
		stmts := functions[name+".revert"].Body.List
		if name == "resetObjectChange" {
			// The remaining statements restore private storage metadata.
			if len(stmts) != 6 {
				panic("changed account reset")
			}
			stmts = stmts[:1]
		}
		var parts []string
		for _, s := range stmts {
			parts = append(parts, spell(s))
		}
		if strings.Join(parts, " ") != e.goBody {
			panic("unexpected " + name + " undo: " + strings.Join(parts, " "))
		}
		fmt.Printf("  | .%s %s => %s\n", name, e.binders, e.lean)
	}
	fmt.Println()
}

func journals() {
	expect(body("journal.dirty", 1)[0], "j.dirties[addr]++")
	touch := body("stateObject.touch", 2)
	expect(touch[0], "s.db.journal.append(touchChange{ account: &s.address, })")
	expect(touch[1], "if s.address == ripemd { s.db.journal.dirty(s.address) }")
	fmt.Print("-- Explicit journal.dirty, used in addition to touchChange for RIPEMD.\n" +
		"def dirty (l : Ledger) (a : Nat) : Ledger :=\n" +
		"  { l with dirties := put l.dirties a (l.dirties a + 1) }\n\n")
	expect(body("journal.length", 1)[0], "return len(j.entries)")
	ss := body("journal.append", 2)
	add := expression(rhs(ss[0], "j.entries", token.ASSIGN))
	expect(ss[1], "if addr := entry.dirtied(); addr != nil { j.dirties[*addr]++ }")
	fmt.Printf("def record (j : Journal) (entry : Entry) (v : View) : Journal :=\n"+
		"  let d := j.ledger.dirties\n"+
		"  let d' := match dirtied entry with\n"+
		"    | none => d\n"+
		"    | some a => put d a (d a + 1)\n"+
		"  ⟨⟨v, d'⟩, %s⟩\n\n", add)

	ss = body("journal.revert", 2)
	loop := ss[0].(*ast.ForStmt)
	expect(loop.Init, "i := len(j.entries) - 1")
	expect(loop.Cond, "i >= snapshot")
	expect(loop.Post, "i--")
	if len(loop.Body.List) != 2 {
		panic("changed journal replay loop")
	}
	expect(loop.Body.List[0], "j.entries[i].revert(statedb)")
	expect(loop.Body.List[1], "if addr := j.entries[i].dirtied(); addr != nil { if j.dirties[*addr]--; j.dirties[*addr] == 0 { delete(j.dirties, *addr) } }")
	keep := expression(rhs(ss[1], "j.entries", token.ASSIGN))
	fmt.Printf("def unrecord (l : Ledger) (e : Entry) : Ledger :=\n"+
		"  let d := l.dirties\n"+
		"  let d' := match dirtied e with\n"+
		"    | none => d\n"+
		"    | some a => put d a (d a - 1)\n"+
		"  ⟨undo l.view e, d'⟩\n\n"+
		"-- The first argument after the snapshot is one past the current index,\n"+
		"-- so zero represents the loop's negative exit index. none means an\n"+
		"-- out-of-range access. replayPrefix proves that case unreachable.\n"+
		"def replayLoop (entries : List Entry) (snapshot : Nat) : Nat → Ledger → Option Ledger\n"+
		"  | 0, l => some l\n"+
		"  | i + 1, l =>\n"+
		"    if i >= snapshot then\n"+
		"      match entries[i]? with\n"+
		"      | none => none\n"+
		"      | some e => replayLoop entries snapshot i (unrecord l e)\n"+
		"    else some l\n\n"+
		"def rewind (j : Journal) (snapshot : Nat) : Journal :=\n"+
		"  let restored := replayLoop j.entries snapshot j.entries.length j.ledger\n"+
		"  ⟨restored.getD j.ledger, %s⟩\n\n", keep)
}

func main() {
	if len(os.Args) != 2 {
		panic("expected the pinned node directory")
	}
	for _, f := range []string{"statedb.go", "journal.go", "state_object.go"} {
		parse(filepath.Join(os.Args[1], "core", "state", f), false)
	}
	parse(filepath.Join(runtime.GOROOT(), "src", "sort", "search.go"), true)
	fmt.Print("-- Generated by project.go from the selected node and Go sort.Search.\nimport JournalState\n\nnamespace Ghost.Rollback\n\n")
	appendSources()
	entries()
	journals()
	binarySearch()
	snapshots()
	fmt.Println("end Ghost.Rollback")
}
