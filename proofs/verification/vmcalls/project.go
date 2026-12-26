// Extend vmstack's launch table and vmmemory's fee rules. Require the
// entire ordinary handler and host path, apart from disabled trace hooks.
package main

import (
	"fmt"
	"go/ast"
	"os"
	"path/filepath"
	"strings"
	"text/template"
)

type callSpec struct {
	method, kind  string
	value, frozen bool
}

var methods = []callSpec{
	{"Call", "call", true, true},
	{"CallCode", "callCode", true, false},
	{"DelegateCall", "delegate", false, false},
	{"StaticCall", "static", false, true},
}

func handlerSource(m callSpec, writeRevert bool) string {
	names := "addr,inOffset,inSize,retOffset,retSize"
	args := "scope.Contract,toAddr,args,gas"
	if m.value {
		names = "addr,value,inOffset,inSize,retOffset,retSize"
		args += ",&value"
	}
	source := "stack:=scope.Stacktemp:=stack.pop()gas:=interpreter.evm.CallGasTemp" +
		names + ":=stack.pop()" + strings.Repeat(",stack.pop()", strings.Count(names, ",")) +
		"toAddr:=common.Address(addr.Bytes20())args:=scope.Memory.GetPtr(int64(inOffset.Uint64()),int64(inSize.Uint64()))"
	if m.frozen {
		source += "ifscope.Contract.frozen&&!interpreter.evm.frozenCallAllowed(toAddr){returnnil,ErrFrozenCallTarget}"
	}
	if m.method == "Call" {
		source += "ifinterpreter.readOnly&&!value.IsZero(){returnnil,ErrWriteProtection}"
	}
	if m.value {
		source += "if!value.IsZero(){gas+=vars.CallStipend}"
	}
	source += "ret,returnGas,err:=interpreter.evm." + m.method + "(" + args + ")" +
		"iferr!=nil{temp.Clear()interpreter.evm.CallErrorTemp=err}else{temp.SetOne()}stack.push(&temp)iferr==nil"
	if writeRevert {
		source += "||err==ErrExecutionReverted"
	}
	return source + "{scope.Memory.Set(retOffset.Uint64(),retSize.Uint64(),ret)}" +
		"scope.Contract.Gas+=returnGasinterpreter.returnData=retreturnret,nil"
}

// Comparisons cover whole bodies, not just a subsequence of assigned fields.
// The selected execution has no tracer. Keep the branch with debug disabled.
func withoutTracing(fn *ast.BlockStmt) {
	ast.Inspect(fn, func(node ast.Node) bool {
		block, ok := node.(*ast.BlockStmt)
		if !ok {
			return true
		}
		var kept []ast.Stmt
		for _, stmt := range block.List {
			if cond, ok := stmt.(*ast.IfStmt); ok && cond.Init == nil && cond.Else == nil {
				switch text(cond.Cond) {
				case "debug", "evm.Config.Tracer!=nil":
					continue
				}
			}
			kept = append(kept, stmt)
		}
		block.List = kept
		return true
	})
}

func hostSource(m callSpec, depth string, keepRevert bool) string {
	op := strings.ToUpper(m.method)
	factory := "returnnil,0,ErrPolicyFactoryCall"
	native := "nil"
	if m.method == "Call" {
		factory = "returnevm.callPolicyFactory(caller,input,gas,value)"
	}
	if m.value {
		native = "value"
	}
	source := "ifevm.depth" + depth + "int(vars.CallCreateDepth){returnnil,gas,ErrDepth}" +
		"ifghost.IsCommitEntry(addr){returnnil,0,ErrCommitEntryCall}" +
		"ifghost.IsEscrowNativeAccount(addr){returnnil,0,ErrEscrowAccountCall}" +
		"ifaddr==ghost.PolicyFactoryAddress{" + factory + "}" +
		"ifaddr==ghost.EscrowNativeAddress{returnevm.callEscrowNative(" + op + ",caller,input,gas," + native + ")}" +
		"ifaddr==ghost.StatementCheckerAddress{returnevm.callStatementChecker(" + op + ",caller,input,gas," + native + ")}"
	funds := "!evm.Context.CanTransfer(evm.StateDB,caller.Address(),value){returnnil,gas,ErrInsufficientBalance}"
	if m.method == "Call" {
		source += "if!value.IsZero()&&ghost.IsRegisteredPolicy(evm.StateDB,addr){returnnil,gas,ErrPolicyValue}" +
			"if!value.IsZero()&&" + funds + "snapshot:=evm.StateDB.Snapshot()p,isPrecompile:=evm.precompile(addr)debug:=evm.Config.Tracer!=nil" +
			"if!evm.StateDB.Exist(addr){if!isPrecompile&&evm.ChainConfig().IsEnabled(evm.chainConfig.GetEIP161abcTransition,evm.Context.BlockNumber)&&value.IsZero(){returnnil,gas,nil}" +
			"evm.StateDB.CreateAccount(addr)}evm.Context.Transfer(evm.StateDB,caller.Address(),addr,value)ifisPrecompile"
	} else {
		if m.method == "CallCode" {
			source += "if" + funds
		}
		source += "varsnapshot=evm.StateDB.Snapshot()"
		if m.method == "StaticCall" {
			source += "evm.StateDB.AddBalance(addr,new(uint256.Int))"
		}
		source += "ifp,isPrecompile:=evm.precompile(addr);isPrecompile"
	}
	source += "{ret,gas,err=RunPrecompiledContract(p,input,gas)}else{"
	self, value, delegate, code, frozen := "caller.Address()", "value", "", "evm.StateDB.GetCode(addrCopy)", "callerFrozen(caller)"
	switch m.method {
	case "Call":
		source += "code:=evm.StateDB.GetCode(addr)iflen(code)==0{ret,err=nil,nil}else{"
		self, code, frozen = "addrCopy", "code", "ghost.IsRegisteredPolicy(evm.StateDB,addrCopy)"
	case "DelegateCall":
		value, delegate = "nil", ".AsDelegate()"
	case "StaticCall":
		self, value, frozen = "addrCopy", "new(uint256.Int)", "len(contract.Code)!=0&&ghost.IsRegisteredPolicy(evm.StateDB,addrCopy)"
	}
	source += "addrCopy:=addrcontract:=NewContract(caller,AccountRef(" + self + ")," + value + ",gas)" + delegate +
		"contract.SetCallCode(&addrCopy,evm.StateDB.GetCodeHash(addrCopy)," + code + ")contract.frozen=" + frozen +
		fmt.Sprintf("ret,err=run(evm,contract,input,%t)gas=contract.Gas}", m.method == "StaticCall")
	if m.method == "Call" {
		source += "}"
	}
	source += "iferr!=nil{evm.StateDB.RevertToSnapshot(snapshot)iferr!="
	if keepRevert {
		source += "ErrExecutionReverted"
	} else {
		source += "nil"
	}
	return source + "{gas=0}}returnret,gas,err"
}

func frameRules() {
	body("profileChainConfig", "EIP161FBlock:zero()", "EIP214FBlock:zero()", "EIP2929FBlock:zero()")
	body("EVMInterpreter.Run", "{in.evm.depth++deferfunc(){in.evm.depth--}()"+
		"ifreadOnly&&!in.readOnly&&in.evm.ChainConfig().IsEnabled(in.evm.chainConfig.GetEIP214Transition,in.evm.Context.BlockNumber){in.readOnly=truedeferfunc(){in.readOnly=false}()}"+
		"in.returnData=niliflen(contract.Code)==0{returnnil,nil}", "contract.Input=input")
	body("run", "for_,interpreter:=rangeevm.interpreters{ifinterpreter.CanRun(contract.Code){", "returninterpreter.Run(contract,input,readOnly)")
	exact("EVMInterpreter.CanRun", "returntrue")
	exact("callerFrozen", "parent,ok:=caller.(*Contract)returnok&&parent.frozen")
	exact("Contract.AsDelegate", "parent:=c.caller.(*Contract)c.CallerAddress=parent.CallerAddressc.value=parent.valuereturnc")
	exact("NewContract", "c:=&Contract{CallerAddress:caller.Address(),caller:caller,self:object}ifparent,ok:=caller.(*Contract);ok{c.jumpdests=parent.jumpdests}else{c.jumpdests=make(map[common.Hash]bitvec)}c.Gas=gasc.value=valuereturnc")
	exact("Memory.Set", "ifsize>0{ifoffset+size>uint64(len(m.store)){panic(\"invalidmemory:storeempty\")}copy(m.store[offset:offset+size],value)}")
}

func main() {
	memoryProjection()
	load("core/vm/evm.go")
	frameRules()
	host, op := text(body("EVM.Call")), text(body("opCall"))
	depth := ">"
	if strings.Contains(host, "ifevm.depth>=int(vars.CallCreateDepth)") {
		depth = ">="
	}
	keep := strings.Contains(host, "iferr!=ErrExecutionReverted{gas=0}")
	write := strings.Contains(op, "iferr==nil||err==ErrExecutionReverted")
	var opcodes, effects []string
	for _, m := range methods {
		name := "EVM." + m.method
		withoutTracing(body(name))
		exact(name, hostSource(m, depth, keep))
		exact("op"+m.method, handlerSource(m, write))
		n := code(strings.ToUpper(m.method))
		row := table[n]
		require(text(row["execute"]) == "op"+m.method, "call dispatch "+m.method)
		opcodes = append(opcodes, fmt.Sprintf("  | .%s => %d", m.kind, n))
		effects = append(effects, fmt.Sprintf("  | .%s => ⟨%d,%d,%s,%s⟩", m.kind, n, amount(text(row["constantGas"])), shapes(text(row["memorySize"])), tariff(row["dynamicGas"])))
	}
	data := map[string]any{
		"Depth": amount("CallCreateDepth"), "Stipend": amount("CallStipend"), "Op": strings.ReplaceAll(depth, ">=", "≥"),
		"Write": write, "Keep": keep, "Opcodes": strings.Join(opcodes, "\n"), "Effects": strings.Join(effects, "\n"),
	}
	file, err := os.Create(filepath.Join(os.Args[2], "CallRules.lean"))
	require(err == nil, "call output")
	require(template.Must(template.New("calls").Parse(callRules)).Execute(file, data) == nil, "call rules")
	require(file.Close() == nil, "close call rules")
	emitStore()
}

const callRules = `-- Generated from the four ordinary CALL handlers, frame checks,
-- journal placement, stipend and returned-gas branches.
import CallTypes

namespace Ghost.VMCalls

open Ghost.VMMemory (Args Memory Outcome low)

def enterMode (prior request : Bool) := if request && !prior then true else prior

def exitMode (prior request : Bool) := if request && !prior then false else enterMode prior request

def callDepth : Nat := {{.Depth}}
def stipend : Nat := {{.Stipend}}
def keepRevertGas := {{.Keep}}
def writeRevert := {{.Write}}

def opcode : Kind → Nat
{{.Opcodes}}

def takesValue : Kind → Bool
  | .call | .callCode => true
  | .delegate | .static => false

def inputAt (k : Kind) := if takesValue k then 3 else 2
def outputAt (k : Kind) := if takesValue k then 5 else 4
def arity (k : Kind) := if takesValue k then 7 else 6
def amount (k : Kind) (a : Args) := if takesValue k then a 2 else 0
def address (a : Args) := a 1 % 2^160

def bonus (k : Kind) (a : Args) := if amount k a ≠ 0 then stipend else 0

def callee (k : Kind) (p : Parent) (t : Target) (a : Args) : Parent :=
  let dest := address a
  let next := p.depth+1
  match k with
  | .call => ⟨next,dest,p.self,a 2,p.readOnly,t.policy⟩
  | .callCode => ⟨next,p.self,p.self,a 2,p.readOnly,p.frozen⟩
  | .delegate => ⟨next,p.self,p.caller,p.value,p.readOnly,p.frozen⟩
  | .static => ⟨next,dest,p.self,0,true,t.code && t.policy⟩

-- Handler checks happen after the interpreter's gas debit.
def guardCall (k : Kind) (p : Parent) (t : Target) (a : Args) : Option Fatal :=
  if (k = .call || k = .static) && p.frozen && !t.permitted then some .frozenTarget
  else if k = .call && p.readOnly && a 2 ≠ 0 then some .writeProtection
  else none

def dispatch (k : Kind) (p : Parent) (t : Target) (a : Args) : Path :=
  match guardCall k p t a with
  | some err => .stop err
  | none =>
    if p.depth {{.Op}} callDepth then .refused .depth
    else if k = .call && a 2 ≠ 0 && t.policy then .refused .policy
    else if (k = .callCode || (k = .call && a 2 ≠ 0)) && !t.canPay then .refused .funds
    else if k = .call && !t.present && a 2 = 0 then .missing
    else if k = .call && !t.code then .noCode
    else .entered (callee k p t a)

def childResult (x : Child) : Returned :=
  let credit := if x.result ≠ .success && !(keepRevertGas && x.result = .revert) then 0 else x.left
  ⟨some x.result,credit,x.data⟩

def settleChild (grant : Nat) (x : Child) : Path → Option Returned
  | .stop _ => none
  | .refused _ => some ⟨none,grant,[]⟩
  | .missing | .noCode => some ⟨some .success,grant,[]⟩
  | .entered _ => some (childResult x)

def copyOut (mem data : List UInt8) (offset size : Nat) : List UInt8 :=
  if size > 0 then
    let n := min data.length size
    mem.take offset ++ data.take n ++ mem.drop (offset+n)
  else mem

def readIn (mem : List UInt8) (offset size : Nat) : List UInt8 :=
  if size = 0 then []
  else if mem.length > offset then (mem.drop offset).take size else []

def inputs (k : Kind) (a : Args) (mem : List UInt8) :=
  readIn mem (low (a (inputAt k))) (low (a (inputAt k + 1)))

def finish (k : Kind) (a : Args) (debit : Outcome) (mem : List UInt8) (r : Returned) : Resume :=
  let flag := if r.result = some .success then 1 else 0
  let data := if r.result = some .success || (writeRevert && r.result = some .revert) then
    copyOut mem r.data (low (a (outputAt k))) (low (a (outputAt k+1))) else mem
  ⟨low (debit.gas + r.credit),flag,data,r.data⟩

def effect : Kind → VMMemory.Op
{{.Effects}}

def debit (s : Site) :=
  VMMemory.charge (effect s.kind) s.args s.env s.mem s.gas

def grant (s : Site) := low ((debit s).child + bonus s.kind s.args)

def parentResult (s : Site) (mem : List UInt8) (path : Path) (x : Child) : Option Resume :=
  (settleChild (grant s) x path).map (finish s.kind s.args (debit s) mem)

def snapshots : Path → Bool
  | .stop _ | .refused _ => false
  | _ => true

def rollback (x : Child) : Path → Bool
  | .entered _ => decide (x.result ≠ .success)
  | _ => false

end Ghost.VMCalls
`
