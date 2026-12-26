// Project the active balance writes, journal entries and ordinary CALL order.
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
	"strconv"
	"strings"
	"text/template"
)

var files = token.NewFileSet()
var methods = make(map[string]*ast.BlockStmt)
var special string

func require(ok bool, why string) {
	if !ok {
		panic("account mapping: " + why)
	}
}

func text(x ast.Node) string {
	var buf bytes.Buffer
	if err := format.Node(&buf, files, x); err != nil {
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
		switch x := d.(type) {
		case *ast.FuncDecl:
			key := x.Name.Name
			if x.Recv != nil {
				key = strings.TrimPrefix(text(x.Recv.List[0].Type), "*") + "." + key
			}
			methods[key] = x.Body
		case *ast.GenDecl:
			for _, v := range x.Specs {
				if val, ok := v.(*ast.ValueSpec); ok && len(val.Names) == 1 && val.Names[0].Name == "ripemd" {
					call := val.Values[0].(*ast.CallExpr)
					require(text(call.Fun) == "common.HexToAddress", "special address")
					addr, err := strconv.Unquote(text(call.Args[0]))
					if err != nil {
						panic(err)
					}
					n, err := strconv.ParseUint(addr, 16, 64)
					if err != nil {
						panic(err)
					}
					special = strconv.FormatUint(n, 10)
				}
			}
		}
	}
}

func collect() {
	for _, path := range []string{"core/state/journal.go", "core/state/statedb.go", "core/state/state_object.go",
		"core/types/state_account.go", "core/evm.go", "core/vm/evm.go", "core/state_transition.go"} {
		read(path)
	}
}
func body(name string) *ast.BlockStmt {
	b := methods[name]
	require(b != nil, name)
	return b
}

func exact(name, want string) {
	got := text(body(name))
	require(got == strings.Join(strings.Fields("{ "+want+" }"), " "), name)
}

func ordered(name string, steps ...string) {
	s := text(body(name))
	for _, x := range steps {
		_, tail, ok := strings.Cut(s, x)
		require(ok, name+" missing "+x)
		s = tail
	}
}

func unary(x ast.Expr, source, target string) string {
	if text(x) == source {
		return target
	}
	require(text(x) == "!"+source, source+" predicate")
	return "!" + target
}

func flag(x ast.Expr, source, target string) string {
	if text(x) == "!"+source {
		return target
	}
	require(text(x) == source, source+" predicate")
	return "!" + target
}

func count(x ast.Stmt) string {
	s := x.(*ast.IncDecStmt)
	require(text(s.X) == "j.dirties[*addr]", "dirty count")
	if s.Tok == token.INC {
		return "1"
	}
	require(s.Tok == token.DEC, "counter operation")
	return "(-1)"
}

func comparison(x ast.Expr, left, right string) string {
	op := x.(*ast.BinaryExpr)
	require(text(op.X) == left && text(op.Y) == right, left+" comparison")
	switch op.Op {
	case token.EQL:
		return "="
	case token.NEQ:
		return "≠"
	}
	panic("account mapping: comparison")
}

func accountFields(m map[string]string) {
	ordered("newObject", "origin = acct", "created = acct == nil", "acct = types.NewEmptyStateAccount()", "origin: origin", "data: *acct", "created: created")
	ordered("NewEmptyStateAccount", "Balance: new(uint256.Int)", "CodeHash: EmptyCodeHash.Bytes()")
	ordered("StateDB.getDeletedStateObject", "if obj := s.stateObjects[addr]; obj != nil { return obj }",
		"if s.snap != nil", "if acc == nil { return nil }", "s.trie.GetAccount(addr)", "if data == nil { return nil }", "obj := newObject(s, addr, data)", "s.setStateObject(obj)", "return obj")
	exact("StateDB.setStateObject", "s.stateObjects[object.Address()] = object")
	get := body("StateDB.getStateObject").List[0].(*ast.IfStmt)
	cond := get.Cond.(*ast.BinaryExpr)
	require(text(get.Init) == "obj := s.getDeletedStateObject(addr)" && text(cond.X) == "obj != nil" && cond.Op == token.LAND && text(get.Body) == "{ return obj }", "live lookup")
	m["live"] = unary(cond.Y, "obj.deleted", "r.obj.deleted")
	exact("StateDB.getOrNewStateObject", "stateObject := s.getStateObject(addr) if stateObject == nil { stateObject, _ = s.createObject(addr) } return stateObject")
	exact("StateDB.GetBalance", "stateObject := s.getStateObject(addr) if stateObject != nil { return stateObject.Balance() } return common.U2560")
	exact("StateDB.GetNonce", "stateObject := s.getStateObject(addr) if stateObject != nil { return stateObject.Nonce() } return 0")
	exact("stateObject.Balance", "return s.data.Balance")
	exact("stateObject.Nonce", "return s.data.Nonce")
	exact("stateObject.empty", "return s.data.Nonce == 0 && s.data.Balance.IsZero() && bytes.Equal(s.data.CodeHash, types.EmptyCodeHash.Bytes())")
	exact("StateDB.CreateAccount", "newObj, prev := s.createObject(addr) if prev != nil { newObj.setBalance(prev.data.Balance) }")
	ordered("StateDB.createObject", "prev = s.getDeletedStateObject(addr)", "newobj = newObject(s, addr, nil)",
		"if prev == nil { s.journal.append(createObjectChange{account: &addr}) } else {",
		"_, prevdestruct := s.stateObjectsDestruct[prev.address]", "s.stateObjectsDestruct[prev.address] = prev.origin",
		"prevAccount, ok := s.accountsOrigin[prev.address]", "s.journal.append(resetObjectChange{",
		"account: &addr, prev: prev, prevdestruct: prevdestruct, prevAccount: s.accounts[prev.addrHash],",
		"prevStorage: s.storages[prev.addrHash], prevAccountOriginExist: ok, prevAccountOrigin: prevAccount,",
		"prevStorageOrigin: s.storagesOrigin[prev.address]", "delete(s.accounts, prev.addrHash)",
		"delete(s.storages, prev.addrHash)", "delete(s.accountsOrigin, prev.address)", "delete(s.storagesOrigin, prev.address)",
		"s.setStateObject(newobj)", "return newobj, prev", "return newobj, nil")
	create := body("StateDB.createObject").List
	require(len(create) == 6, "creation shape")
	replacement := create[2].(*ast.IfStmt).Else.(*ast.BlockStmt)
	m["marked"] = flag(replacement.List[1].(*ast.IfStmt).Cond, "prevdestruct", "r.marker.isSome")
	carry := create[4].(*ast.IfStmt).Cond.(*ast.BinaryExpr)
	require(text(carry.X) == "prev != nil" && carry.Op == token.LAND, "carry")
	m["carry"] = unary(carry.Y, "prev.deleted", "r.obj.deleted")
}

func restoreFields(m map[string]string) {
	exact("createObjectChange.revert", "delete(s.stateObjects, *ch.account) delete(s.stateObjectsDirty, *ch.account)")
	reset := body("resetObjectChange.revert").List
	require(len(reset) == 6 && text(reset[0]) == "s.setStateObject(ch.prev)", "reset")
	first := reset[1].(*ast.IfStmt)
	require(text(first.Body) == "{ delete(s.stateObjectsDestruct, ch.prev.address) }", "restore marker")
	m["restoreMarker"] = flag(first.Cond, "ch.prevdestruct", "marked")
	for i, row := range []struct{ field, saved, key string }{
		{"account", "prevAccount", "s.accounts[ch.prev.addrHash]"},
		{"storage", "prevStorage", "s.storages[ch.prev.addrHash]"},
		{"accountOrigin", "prevAccountOrigin", "s.accountsOrigin[ch.prev.address]"},
		{"storageOrigin", "prevStorageOrigin", "s.storagesOrigin[ch.prev.address]"},
	} {
		guard := reset[i+2].(*ast.IfStmt)
		require(guard.Else == nil && text(guard.Body) == "{ "+row.key+" = ch."+row.saved+" }", "restore "+row.field)
		term := "saved." + row.field + ".isSome"
		if row.field == "accountOrigin" {
			term = unary(guard.Cond, "ch.prevAccountOriginExist", term)
		} else if comparison(guard.Cond, "ch."+row.saved, "nil") == "=" {
			term = "!" + term
		}
		m[row.field] = term
	}
	exact("balanceChange.revert", "s.getStateObject(*ch.account).setBalance(ch.prev)")
	exact("nonceChange.revert", "s.getStateObject(*ch.account).setNonce(ch.prev)")
	exact("selfDestructChange.revert", "obj := s.getStateObject(*ch.account) if obj != nil { obj.selfDestructed = ch.prev obj.setBalance(ch.prevbalance) }")
	exact("touchChange.revert", "")
	exact("refundChange.revert", "s.refund = ch.prev")
	for _, name := range []string{"createObject", "resetObject", "balance", "nonce", "selfDestruct", "touch"} {
		exact(name+"Change.dirtied", "return ch.account")
	}
	exact("refundChange.dirtied", "return nil")
}
func arithmetic(method, term string) string {
	xs := body(method).List
	require(len(xs) == 2 && text(xs[0].(*ast.IfStmt).Cond) == "amount.IsZero()", method+" guard")
	write := xs[1].(*ast.ExprStmt).X.(*ast.CallExpr)
	require(text(write.Fun) == "s.SetBalance" && len(write.Args) == 1, method+" setter")
	value := write.Args[0].(*ast.CallExpr)
	op := value.Fun.(*ast.SelectorExpr)
	require(text(op.X) == "new(uint256.Int)" && len(value.Args) == 2 && text(value.Args[0]) == "s.Balance()" && text(value.Args[1]) == "amount", method+" operands")
	switch op.Sel.Name {
	case "Add":
		return "(" + term + " + n) % word"
	case "Sub":
		return "(" + term + " + word - n) % word"
	}
	panic("account mapping: unsigned arithmetic")
}

func writes(m map[string]string) {
	require(special != "", "missing special address")
	m["special"] = special
	for _, name := range []string{"AddBalance", "SubBalance", "SetBalance", "SetNonce"} {
		arg := "amount"
		if name == "SetNonce" {
			arg = "nonce"
		}
		exact("StateDB."+name, "stateObject := s.getOrNewStateObject(addr) if stateObject != nil { stateObject."+name+"("+arg+") }")
	}
	exact("stateObject.SetBalance", "s.db.journal.append(balanceChange{ account: &s.address, prev: new(uint256.Int).Set(s.data.Balance), }) s.setBalance(amount)")
	exact("stateObject.setBalance", "s.data.Balance = amount")
	exact("stateObject.SetNonce", "s.db.journal.append(nonceChange{ account: &s.address, prev: s.data.Nonce, }) s.setNonce(nonce)")
	exact("stateObject.setNonce", "s.data.Nonce = nonce")
	m["add"] = arithmetic("stateObject.AddBalance", "r.obj.balance")
	m["sub"] = arithmetic("stateObject.SubBalance", "nodeBalance k.values a")
	zero := body("stateObject.AddBalance").List[0].(*ast.IfStmt).Body.List
	require(len(zero) == 2 && text(zero[1]) == "return", "zero addition")
	touch := zero[0].(*ast.IfStmt)
	require(text(touch.Body) == "{ s.touch() }", "zero touch")
	m["empty"] = unary(touch.Cond, "s.empty()", "nodeEmpty r.obj")
	require(text(body("stateObject.SubBalance").List[0]) == "if amount.IsZero() { return }", "zero subtraction")
	site := body("stateObject.touch").List
	require(len(site) == 2 && text(site[0]) == "s.db.journal.append(touchChange{ account: &s.address, })", "touch entry")
	extra := site[1].(*ast.IfStmt)
	require(text(extra.Body) == "{ s.db.journal.dirty(s.address) }", "explicit dirty")
	m["touch"] = comparison(extra.Cond, "s.address", "ripemd")
	exact("journal.dirty", "j.dirties[addr]++")
	exact("StateDB.SelfDestruct", "stateObject := s.getStateObject(addr) if stateObject == nil { return } s.journal.append(selfDestructChange{ account: &addr, prev: stateObject.selfDestructed, prevbalance: new(uint256.Int).Set(stateObject.Balance()), }) stateObject.markSelfdestructed() stateObject.data.Balance = new(uint256.Int)")
	exact("stateObject.markSelfdestructed", "s.selfDestructed = true")
	ordered("StateDB.Selfdestruct6780", "stateObject := s.getStateObject(addr)", "if stateObject == nil { return }", "s.SelfDestruct(addr)")
	m["restricted"] = unary(body("StateDB.Selfdestruct6780").List[2].(*ast.IfStmt).Cond, "stateObject.created", "r.obj.created")
	exact("StateDB.AddRefund", "s.journal.append(refundChange{prev: s.refund}) s.refund += gas")
}

func history(m map[string]string) {
	ordered("journal.append", "j.entries = append(j.entries, entry)", "if addr := entry.dirtied(); addr != nil")
	m["count"] = count(body("journal.append").List[1].(*ast.IfStmt).Body.List[0])
	ordered("journal.revert", "for i := len(j.entries) - 1; i >= snapshot; i--", "j.entries[i].revert(statedb)",
		"if addr := j.entries[i].dirtied(); addr != nil", "j.dirties[*addr] == 0",
		"delete(j.dirties, *addr)", "j.entries = j.entries[:snapshot]")
	loop := body("journal.revert").List[0].(*ast.ForStmt)
	m["drop"] = count(loop.Body.List[1].(*ast.IfStmt).Body.List[0].(*ast.IfStmt).Init)
	exact("StateDB.Snapshot", "id := s.nextRevisionId s.nextRevisionId++ s.validRevisions = append(s.validRevisions, revision{id, s.journal.length()}) return id")
	exact("journal.length", "return len(j.entries)")
	exact("StateDB.RevertToSnapshot", `idx := sort.Search(len(s.validRevisions), func(i int) bool { return s.validRevisions[i].id >= revid })
 if idx == len(s.validRevisions) || s.validRevisions[idx].id != revid { panic(fmt.Errorf("revision id %v cannot be reverted", revid)) }
 snapshot := s.validRevisions[idx].journalIndex s.journal.revert(s, snapshot) s.validRevisions = s.validRevisions[:idx]`)
	exact("StateDB.clearJournalAndRefund", "if len(s.journal.entries) > 0 { s.journal = newJournal() s.refund = 0 } s.validRevisions = s.validRevisions[:0]")
	ordered("StateDB.Finalise", "for addr := range s.journal.dirties", "obj, exist := s.stateObjects[addr]",
		"if !exist { continue }", "obj.deleted = true",
		"if _, ok := s.stateObjectsDestruct[obj.address]; !ok { s.stateObjectsDestruct[obj.address] = obj.origin }",
		"delete(s.accounts, obj.addrHash)", "delete(s.storages, obj.addrHash)",
		"delete(s.accountsOrigin, obj.address)", "delete(s.storagesOrigin, obj.address)",
		"else { obj.finalise(true) }", "obj.created = false", "s.stateObjectsPending[addr] = struct{}{}",
		"s.stateObjectsDirty[addr] = struct{}{}", "s.clearJournalAndRefund()")
	prune := body("StateDB.Finalise").List[1].(*ast.RangeStmt).Body.List[2].(*ast.IfStmt).Cond.(*ast.BinaryExpr)
	require(text(prune.X) == "obj.selfDestructed" && text(prune.Y) == "(deleteEmptyObjects && obj.empty())" &&
		(prune.Op == token.LOR || prune.Op == token.LAND), "delete empty")
	m["prune"] = prune.Op.String()
}

func moneyDirection(x ast.Expr, amount string) string {
	call := x.(*ast.CallExpr)
	target := call.Fun.(*ast.SelectorExpr)
	require(len(call.Args) == 2 && text(call.Args[1]) == amount, "posting amount")
	receiver := map[string]string{"sender": "payer", "recipient": "to", "st.msg.From": "payer",
		"st.evm.Context.Coinbase": "beneficiary"}[text(call.Args[0])]
	op := map[string]string{"SubBalance": ".sub", "AddBalance": ".add"}[target.Sel.Name]
	require(receiver != "" && op != "" && (text(target.X) == "db" || text(target.X) == "st.state"), "posting destination")
	return op + " " + receiver
}

func posting(method, amount string) string {
	var result string
	ast.Inspect(body(method), func(n ast.Node) bool {
		x, ok := n.(*ast.CallExpr)
		if !ok || len(x.Args) != 2 || text(x.Args[1]) != amount {
			return true
		}
		if sel, ok := x.Fun.(*ast.SelectorExpr); ok && text(sel.X) == "st.state" {
			require(result == "", "repeated posting")
			result = moneyDirection(x, amount)
		}
		return true
	})
	require(result != "", method+" posting")
	return result
}

func fees(m map[string]string) {
	ordered("StateTransition.buyGas", "st.gp.SubGas(st.msg.GasLimit)", "st.initialGas = st.msg.GasLimit", "mgvalU256", "st.state.")
	ordered("StateTransition.TransitionDb", "default: st.state.SetNonce(msg.From, st.state.GetNonce(sender.Address())+1)",
		"st.evm.Call(sender, st.to(), msg.Data, st.gasRemaining, value)", "st.evm.TakeUnverifiable()",
		"st.refundGas(vars.RefundQuotientEIP3529)", "effectiveTip = cmath.BigMin", "fee.Mul(fee, effectiveTipU256)",
		"st.state.", "return &ExecutionResult")
	ordered("StateTransition.refundGas", "st.state.GetRefund()", "st.gasRemaining += refund", "remaining.Mul(",
		"st.state.", "st.gp.AddGas(st.gasRemaining)")
	m["buy"] = posting("StateTransition.buyGas", "mgvalU256")
	m["return"] = posting("StateTransition.refundGas", "remaining")
	m["reward"] = posting("StateTransition.TransitionDb", "fee")
	tx := body("Transfer").List
	require(len(tx) == 2, "transfer length")
	m["first"] = moneyDirection(tx[0].(*ast.ExprStmt).X, "amount")
	m["second"] = moneyDirection(tx[1].(*ast.ExprStmt).X, "amount")
	ordered("EVM.Call", "evm.Context.CanTransfer(", "snapshot := evm.StateDB.Snapshot()", "if !evm.StateDB.Exist(addr)",
		"if !isPrecompile && evm.ChainConfig().IsEnabled(evm.chainConfig.GetEIP161abcTransition, evm.Context.BlockNumber) && value.IsZero()",
		"return nil, gas, nil", "evm.StateDB.CreateAccount(addr)", "evm.Context.Transfer(evm.StateDB, caller.Address(), addr, value)",
		"ret, err = run(evm, contract, input, false)", "evm.StateDB.RevertToSnapshot(snapshot)", "if err != ErrExecutionReverted { gas = 0 }")
	calls := body("EVM.Call").List
	m["halt"] = comparison(calls[len(calls)-2].(*ast.IfStmt).Cond, "err", "nil")
}

func main() {
	collect()
	m := map[string]string{}
	accountFields(m)
	restoreFields(m)
	writes(m)
	history(m)
	fees(m)
	t := template.Must(template.New("account").Option("missingkey=error").Parse(layout))
	if err := t.Execute(os.Stdout, m); err != nil {
		panic(err)
	}
	fmt.Println("-- Next module")
	u := template.Must(template.New("calls").Option("missingkey=error").Parse(calls))
	if err := u.Execute(os.Stdout, m); err != nil {
		panic(err)
	}
}

const layout = `-- Generated by project.go from the account and journal paths.
import AccountValues

namespace Ghost.AccountJournal

def nodeSpecial : Address := {{.special}}

def nodeEmpty (o : Object) : Bool :=
  o.nonce == 0 && o.balance == 0 && o.code == 0

def nodeLive (v : Values) (a : Address) : Option Row :=
  (v.rows a).filter (fun r => {{.live}})

def nodeBalance (v : Values) (a : Address) : Nat :=
  ((nodeLive v a).getD default).obj.balance

def nodeNonce (v : Values) (a : Address) : Nat :=
  ((nodeLive v a).getD default).obj.nonce

def nodeMarked (r : Row) : Option (Option Nat) :=
  if {{.marked}} then r.marker else some r.obj.origin

def nodeReset (r : Row) : Row :=
  {r with
    obj := {created := true, balance := if {{.carry}} then r.obj.balance else 0},
    marker := nodeMarked r, cache := {}}

def nodeRestoreCache (saved current : Cache) : Cache :=
  ⟨if {{.account}} then saved.account else current.account,
   if {{.storage}} then saved.storage else current.storage,
   if {{.accountOrigin}} then saved.accountOrigin else current.accountOrigin,
   if {{.storageOrigin}} then saved.storageOrigin else current.storageOrigin⟩

def nodeRestoreRow (current : Row) (old : Object) (marked : Bool) (saved : Cache) : Row :=
  {current with
    obj := old, marker := if {{.restoreMarker}} then current.marker else none,
    cache := nodeRestoreCache saved current.cache}

def nodeUndo (v : Values) : Entry → Option Values
  | .create a => some (v.put a none)
  | .reset a old marked saved => do
    let r ← v.rows a
    return v.put a (some (nodeRestoreRow r old marked saved))
  | .balance a previous => do
    let r ← nodeLive v a
    return v.setObj a r {r.obj with balance := previous}
  | .nonce a previous => do
    let r ← nodeLive v a
    return v.setObj a r {r.obj with nonce := previous}
  | .destruct a previous amount =>
    match nodeLive v a with
    | none => some v
    | some r => some (v.setObj a r {r.obj with destructed := previous, balance := amount})
  | .touch _ => some v
  | .refund previous => some {v with refund := previous}

def nodeAffected : Entry → Option Address
  | .create a | .reset a .. | .balance a .. | .nonce a .. | .destruct a .. | .touch a => some a
  | .refund _ => none

def nodeCount (d : Address → Int) (e : Entry) (n : Int) : Address → Int :=
  match nodeAffected e with
  | none => d
  | some a => alter d a (d a + n)

def nodeRecord (j : Journal) (e : Entry) (v : Values) : Journal :=
  ⟨⟨v, nodeCount j.now.counts e {{.count}}⟩, j.entries ++ [e]⟩

def nodeReverse (e : Entry) (now : Ledger) : Option Ledger := do
  let v ← nodeUndo now.state e
  return ⟨v, nodeCount now.counts e {{.drop}}⟩

def nodeCreate (j : Journal) (a : Address) : Journal :=
  let v := j.values
  match v.rows a with
  | none => nodeRecord j (.create a) (v.put a (some {obj := {created := true}}))
  | some r => nodeRecord j (.reset a r.obj r.marker.isSome r.cache) (v.put a (some (nodeReset r)))

def nodeEnsure (j : Journal) (a : Address) : Journal :=
  if (nodeLive j.values a).isNone then nodeCreate j a else j

def nodeSet (j : Journal) (a : Address) (amount : Nat) : Journal :=
  let r := (nodeLive j.values a).getD default
  nodeRecord j (.balance a r.obj.balance) (j.values.setObj a r {r.obj with balance := amount})

def nodeSetNonce (j : Journal) (a : Address) (n : Nat) : Journal :=
  let r := (nodeLive j.values a).getD default
  nodeRecord j (.nonce a r.obj.nonce) (j.values.setObj a r {r.obj with nonce := n})

def nodeDestruct (j : Journal) (a : Address) (restricted : Bool) : Journal :=
  match nodeLive j.values a with
  | none => j
  | some r =>
    if !restricted || {{.restricted}} then
      nodeRecord j (.destruct a r.obj.destructed r.obj.balance)
        (j.values.setObj a r {r.obj with destructed := true, balance := 0})
    else j

def nodeAdd (j : Journal) (a : Address) (n : Nat) : Work :=
  let k := nodeEnsure j a
  let r := (nodeLive k.values a).getD default
  if n = 0 then
    if {{.empty}} then
      ⟨nodeRecord k (.touch a) k.values, if a {{.touch}} nodeSpecial then 1 else 0⟩
    else ⟨k,0⟩
  else ⟨nodeSet k a ({{.add}}),0⟩

def nodeSub (j : Journal) (a : Address) (n : Nat) : Journal :=
  let k := nodeEnsure j a
  if n = 0 then k else nodeSet k a ({{.sub}})

def nodeOp (j : Journal) : Op → Work
  | .make a => ⟨nodeCreate j a,0⟩
  | .set a n => ⟨nodeSet (nodeEnsure j a) a n,0⟩
  | .nonce a n => ⟨nodeSetNonce (nodeEnsure j a) a n,0⟩
  | .add a n => nodeAdd j a n
  | .sub a n => ⟨nodeSub j a n,0⟩
  | .destruct a => ⟨nodeDestruct j a false,0⟩
  | .restricted a => ⟨nodeDestruct j a true,0⟩
  | .refund n =>
    ⟨nodeRecord j (.refund j.values.refund)
       {j.values with refund := (j.values.refund + n) % gasWord},0⟩

def nodeWrite (w : Work) (op : Op) : Work :=
  let result := nodeOp w.journal op
  {result with extra := w.extra + result.extra}

def nodeDirty (w : Work) (a : Address) : Int :=
  w.journal.now.counts a + if a = nodeSpecial then (w.extra : Int) else 0

def nodeFinishRow (r : Row) (prune : Bool) : Row :=
  let next := if r.obj.destructed {{.prune}} (prune && nodeEmpty r.obj) then
      {r with obj := {r.obj with deleted := true}, marker := nodeMarked r, cache := {}}
    else r
  {next with obj := {next.obj with created := false}, pending := true, dirty := true}

def nodeFinal (w : Work) (prune : Bool) : Work :=
  let v := w.journal.values
  let rows := fun a => if nodeDirty w a = 0 then v.rows a else
    (v.rows a).map (fun r => nodeFinishRow r prune)
  if w.journal.entries.length > 0 then
    ⟨⟨⟨⟨rows,0⟩,fun _ => 0⟩,[]⟩,0⟩
  else ⟨⟨⟨{v with rows},w.journal.now.counts⟩,[]⟩,w.extra⟩

-- Undo the suffix in descending order. Revisions use the binary
-- search already projected and proved for the shared journal.
def nodeRewind (j : Journal) (k : Nat) : Option Journal := do
  let previous ← (j.entries.drop k).foldrM nodeReverse j.now
  return ⟨previous,j.entries.take k⟩

def nodeSnapshot (s : DB) : Nat × DB :=
  let id := s.nextId
  (id, {s with nextId := id + 1, live := s.live ++ [⟨id,s.current.journal.entries.length⟩]})

def nodeRevert (s : DB) (id : Nat) : Option DB :=
  let i := Ghost.Rollback.search s.live.length fun j =>
    decide ((s.live[j]?.getD default).id ≥ id)
  if i == s.live.length || (s.live[i]?.getD default).id != id then none else do
    let j ← nodeRewind s.current.journal (s.live[i]?.getD default).journalIndex
    return {s with current := {s.current with journal := j}, live := s.live.take i}

def nodeStep (s : DB) : Command → Option DB
  | .write op => some {s with current := nodeWrite s.current op}
  | .save => some (nodeSnapshot s).2
  | .restore id => nodeRevert s id
  | .finalise prune => some {s with current := nodeFinal s.current prune, live := []}

end Ghost.AccountJournal
`

const calls = `-- Generated by project.go for ordinary, non-precompile Ghost account calls.
import AccountHistory
import GasRules

namespace Ghost.AccountJournal

open Ghost.GasFees (Offer Usage Halt prepay returnValue reward)

def nonceAt (w : Work) (a : Address) := nodeNonce w.journal.values a

def nodePrepaid (w : Work) (payer : Address) (o : Offer) : Work :=
  let paid := nodeWrite w ({{.buy}} (prepay o))
  nodeWrite paid (.nonce payer ((nonceAt paid payer + 1) % gasWord))

def nodeCallOps (w : Work) (payer to : Address) (amount : Nat) (extra : List Op) : List Op :=
  let actions : List Op := [{{.first}} amount,{{.second}} amount] ++ extra
  if (nodeLive w.journal.values to).isNone then
    if amount = 0 then [] else .make to :: actions
  else actions

def nodeCall (s : DB) (payer to : Address) (amount : Nat) (extra : List Op)
    (halt : Halt) : Option DB :=
  let (id,saved) := nodeSnapshot s
  let after := execute saved (nodeCallOps s.current payer to amount extra)
  if halt {{.halt}} .success then nodeRevert after id else some after

def nodeUsage (w : Work) (halt : Halt) (left : Nat) : Usage :=
  ⟨if halt = .exceptional then 0 else left, w.journal.values.refund⟩

def nodePay (w : Work) (payer beneficiary : Address) (o : Offer) (u : Usage) : Work :=
  let returned := nodeWrite w ({{.return}} (returnValue o u))
  nodeWrite returned ({{.reward}} (reward o u))

def nodeTransaction (s : DB) (payer to beneficiary : Address) (o : Offer) (extra : List Op)
    (halt : Halt) (left : Nat) : Option (DB × Usage) := do
  let start := {s with current := nodePrepaid s.current payer o}
  let after ← nodeCall start payer to o.value extra halt
  let u := nodeUsage after.current halt left
  return ({after with current := nodePay after.current payer beneficiary o u},u)

end Ghost.AccountJournal
`
