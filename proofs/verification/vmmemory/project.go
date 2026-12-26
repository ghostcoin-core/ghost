// Extend the existing Ghost stack-table projection with the memory callbacks
// attached to the same table entries. Build only in a temporary directory.
package main

import (
	"fmt"
	"go/ast"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"text/template"
)

func amount(name string) int {
	expr := declarations[strings.TrimPrefix(name, "vars.")]
	require(expr != nil, "gas constant "+name)
	if call, ok := expr.(*ast.CallExpr); ok {
		require(text(call.Fun) == "uint64", name)
		expr = call.Args[0]
	}
	return number(text(expr))
}

func constants() map[string]any {
	require(text(declarations["MaxUint64"]) == "1<<64-1", "MaxUint64")
	require(text(declarations["MaxInitCodeSize"]) == "2*MaxCodeSize", "MaxInitCodeSize")
	result := map[string]any{"MaxInit": 2 * amount("MaxCodeSize")}
	for _, key := range []string{"MemoryGas", "QuadCoeffDiv", "LogGas", "LogTopicGas", "LogDataGas",
		"ColdAccountAccessCostEIP2929", "WarmStorageReadCostEIP2929", "CallValueTransferGas", "CallNewAccountGas"} {
		result[key] = amount(key)
	}
	fn := body("memoryGasCost")
	literal := text(fn.List[1].(*ast.IfStmt).Cond.(*ast.BinaryExpr).Y)
	n, err := strconv.ParseUint(literal, 0, 64)
	require(err == nil, "memory cap")
	result["Cap"] = n
	exact("memoryGasCost", "ifnewMemSize==0{return0,nil}ifnewMemSize>"+literal+"{return0,ErrGasUintOverflow}"+
		"newMemSizeWords:=toWordSize(newMemSize)newMemSize=newMemSizeWords*32ifnewMemSize>uint64(mem.Len()){"+
		"square:=newMemSizeWords*newMemSizeWordslinCoef:=newMemSizeWords*vars.MemoryGasquadCoef:=square/vars.QuadCoeffDiv"+
		"newTotalFee:=linCoef+quadCoeffee:=newTotalFee-mem.lastGasCostmem.lastGasCost=newTotalFeereturnfee,nil}return0,nil")
	return result
}

func arithmetic() {
	exact("calcMemSize64", "if!l.IsUint64(){return0,true}returncalcMemSize64WithUint(off,l.Uint64())")
	exact("calcMemSize64WithUint", "iflength64==0{return0,false}offset64,overflow:=off.Uint64WithOverflow()"+
		"ifoverflow{return0,true}val:=offset64+length64returnval,val<offset64")
	exact("toWordSize", "ifsize>math.MaxUint64-31{returnmath.MaxUint64/32+1}return(size+31)/32")
	exact("SafeMul", "hi,lo:=bits.Mul64(x,y)returnlo,hi!=0")
	exact("SafeAdd", "sum,carryOut:=bits.Add64(x,y,0)returnsum,carryOut!=0")
	exact("Contract.UseGas", "ifc.Gas<gas{returnfalse}c.Gas-=gasreturntrue")
	exact("Memory.Len", "returnlen(m.store)")
	exact("NewMemory", "return&Memory{}")
	exact("Memory.Resize", "ifuint64(m.Len())<size{m.store=append(m.store,make([]byte,size-uint64(m.Len()))...)}")
	body("EVMInterpreter.Run", "mem=NewMemory()", "in.evm.CallGasTemp=0", "operation:=in.table[op]",
		"cost=operation.constantGas", "if!contract.UseGas(cost){returnnil,ErrOutOfGas}",
		"ifoperation.dynamicGas!=nil{varmemorySizeuint64ifoperation.memorySize!=nil{memSize,overflow:=operation.memorySize(stack)",
		"ifoverflow{returnnil,ErrGasUintOverflow}",
		"ifmemorySize,overflow=math.SafeMul(toWordSize(memSize),32);overflow{returnnil,ErrGasUintOverflow}}",
		"dynamicCost,err=operation.dynamicGas(in.evm,contract,stack,mem,memorySize)",
		"iferr!=nil||!contract.UseGas(dynamicCost){returnnil,ErrOutOfGas}",
		"ifmemorySize>0{mem.Resize(memorySize)}", "res,err=operation.execute(&pc,in,callContext)")
}

func shapes(name string) string {
	src := text(body(name))
	call := `calcMemSize64\(stack\.Back\(([0-9]+)\),stack\.Back\(([0-9]+)\)\)`
	single := regexp.MustCompile(`^\{return` + call + `\}$`).FindStringSubmatch(src)
	if single != nil {
		return ".region " + strings.Join(single[1:], " ")
	}
	fixed := regexp.MustCompile(`^\{returncalcMemSize64WithUint\(stack\.Back\(([0-9]+)\),([0-9]+)\)\}$`).FindStringSubmatch(src)
	if fixed != nil {
		return ".fixed " + strings.Join(fixed[1:], " ")
	}
	if name == "memoryMcopy" {
		exact(name, "mStart:=stack.Back(0)ifstack.Back(1).Gt(mStart){mStart=stack.Back(1)}returncalcMemSize64(mStart,stack.Back(2))")
		return ".move 0 1 2"
	}
	pair := regexp.MustCompile(`^\{x,overflow:=` + call + `ifoverflow\{return0,true\}y,overflow:=` + call +
		`ifoverflow\{return0,true\}ifx>y\{returnx,false\}returny,false\}$`).FindStringSubmatch(src)
	require(pair != nil, name)
	return ".pair " + strings.Join(pair[1:], " ")
}

func directFees() {
	exact("pureMemoryGascost", "returnmemoryGasCost(mem,memorySize)")
	gas := "gas,err:=memoryGasCost(mem,memorySize)iferr!=nil{return0,err}"
	overflow := "overflow{return0,ErrGasUintOverflow}"
	body("memoryCopierGas", gas, "words,overflow:=stack.Back(stackpos).Uint64WithOverflow()if"+overflow,
		"ifwords,overflow=math.SafeMul(toWordSize(words),vars.CopyGas);"+overflow,
		"ifgas,overflow=math.SafeAdd(gas,words);"+overflow+"returngas,nil")
	body("gasExtCodeCopyEIP2929", "gas,err:=gasExtCodeCopy(evm,contract,stack,mem,memorySize)iferr!=nil{return0,err}",
		"addr:=common.Address(stack.peek().Bytes20())if!evm.StateDB.AddressInAccessList(addr)",
		"ifgas,overflow=math.SafeAdd(gas,vars.ColdAccountAccessCostEIP2929-vars.WarmStorageReadCostEIP2929);"+overflow)
	body("gasKeccak256", gas, "wordGas,overflow:=stack.Back(1).Uint64WithOverflow()if"+overflow,
		"ifwordGas,overflow=math.SafeMul(toWordSize(wordGas),vars.Keccak256WordGas);"+overflow,
		"ifgas,overflow=math.SafeAdd(gas,wordGas);"+overflow+"returngas,nil")
	body("makeGasLog", "requestedSize,overflow:=stack.Back(1).Uint64WithOverflow()if"+overflow, gas,
		"ifgas,overflow=math.SafeAdd(gas,vars.LogGas);"+overflow,
		"ifgas,overflow=math.SafeAdd(gas,n*vars.LogTopicGas);"+overflow,
		"ifmemorySizeGas,overflow=math.SafeMul(requestedSize,vars.LogDataGas);"+overflow,
		"ifgas,overflow=math.SafeAdd(gas,memorySizeGas);"+overflow+"returngas,nil")
	for name, rate := range map[string]string{"gasCreateEip3860": "vars.InitCodeWordGas",
		"gasCreate2Eip3860": "(vars.InitCodeWordGas+vars.Keccak256WordGas)"} {
		exact(name, gas+"size,overflow:=stack.Back(2).Uint64WithOverflow()ifoverflow||size>vars.MaxInitCodeSize{return0,ErrGasUintOverflow}"+
			"moreGas:="+rate+"*((size+31)/32)ifgas,overflow=math.SafeAdd(gas,moreGas);"+overflow+"returngas,nil")
	}
}

func callFees() {
	body("profileChainConfig", "EIP150Block:zero()", "EIP161FBlock:zero()", "EIP2929FBlock:zero()")
	exact("callGas", "ifisEip150{availableGas=availableGas-basegas:=availableGas-availableGas/64"+
		"if!callCost.IsUint64()||gas<callCost.Uint64(){returngas,nil}}if!callCost.IsUint64(){return0,ErrGasUintOverflow}returncallCost.Uint64(),nil")
	body("makeCallVariantGasCallEIP2929", "addr:=common.Address(stack.Back(1).Bytes20())",
		"warmAccess:=evm.StateDB.AddressInAccessList(addr)",
		"coldCost:=vars.ColdAccountAccessCostEIP2929-vars.WarmStorageReadCostEIP2929",
		"if!warmAccess{evm.StateDB.AddAddressToAccessList(addr)if!contract.UseGas(coldCost){return0,ErrOutOfGas}}",
		"gas,err:=oldCalculator(evm,contract,stack,mem,memorySize)ifwarmAccess||err!=nil{returngas,err}",
		"contract.Gas+=coldCost", "ifgas,overflow=math.SafeAdd(gas,coldCost);overflow{return0,ErrGasUintOverflow}returngas,nil")
	memory := "memoryGas,err:=memoryGasCost(mem,memorySize)iferr!=nil{return0,err}"
	add := "ifgas,overflow=math.SafeAdd(gas,memoryGas);overflow{return0,ErrGasUintOverflow}"
	body("gasCall", "transfersValue=!stack.Back(2).IsZero()address=common.Address(stack.Back(1).Bytes20())",
		"GetEIP161abcTransition,evm.Context.BlockNumber){iftransfersValue&&evm.StateDB.Empty(address){gas+=vars.CallNewAccountGas}",
		"iftransfersValue{gas+=vars.CallValueTransferGas}", memory, add)
	body("gasCallCode", memory, "ifstack.Back(2).Sign()!=0{gas+=vars.CallValueTransferGas}", add)
	for _, name := range []string{"gasStaticCall", "gasDelegateCall"} {
		body(name, "gas,err:=memoryGasCost(mem,memorySize)iferr!=nil{return0,err}")
	}
	for _, name := range []string{"gasCall", "gasCallCode", "gasStaticCall", "gasDelegateCall"} {
		body(name, "evm.CallGasTemp,err=callGas(evm.ChainConfig().IsEnabled(evm.chainConfig.GetEIP150Transition,evm.Context.BlockNumber),contract.Gas,gas,stack.Back(0))",
			"iferr!=nil{return0,err}", "ifgas,overflow=math.SafeAdd(gas,evm.CallGasTemp);overflow{return0,ErrGasUintOverflow}returngas,nil")
	}
}

func tariff(expr ast.Expr) string {
	name := text(expr)
	switch name {
	case "gasKeccak256":
		return fmt.Sprintf(".perWord 1 %d false", amount("Keccak256WordGas"))
	case "gasCreateEip3860":
		return fmt.Sprintf(".init 2 %d", amount("InitCodeWordGas"))
	case "gasCreate2Eip3860":
		return fmt.Sprintf(".init 2 %d", amount("InitCodeWordGas")+amount("Keccak256WordGas"))
	}
	if call, ok := expr.(*ast.CallExpr); ok {
		require(text(call.Fun) == "makeGasLog", name)
		return fmt.Sprintf(".events 1 %d", number(text(call.Args[0])))
	}
	ext := name == "gasExtCodeCopyEIP2929"
	if ext {
		name = "gasExtCodeCopy"
	}
	require(declarations[name] != nil, "gas alias "+name)
	alias := declarations[name]
	if text(alias) == "pureMemoryGascost" {
		return ".plain"
	}
	call := alias.(*ast.CallExpr)
	if text(call.Fun) == "memoryCopierGas" {
		return fmt.Sprintf(".perWord %d %d %t", number(text(call.Args[0])), amount("CopyGas"), ext)
	}
	require(text(call.Fun) == "makeCallVariantGasCallEIP2929", name)
	base := text(call.Args[0])
	require(base == "gasCall" || base == "gasCallCode" || base == "gasDelegateCall" || base == "gasStaticCall", name)
	return fmt.Sprintf(".invoke %t %t", base == "gasCall" || base == "gasCallCode", base == "gasCall")
}

func programFees() string {
	exact("opMstore8", "off,val:=scope.Stack.pop(),scope.Stack.pop()scope.Memory.store[off.Uint64()]=byte(val.Uint64())returnnil,nil")
	exact("opMcopy", "var(dst=scope.Stack.pop()src=scope.Stack.pop()length=scope.Stack.pop())scope.Memory.Copy(dst.Uint64(),src.Uint64(),length.Uint64())returnnil,nil")
	exact("Memory.Copy", "iflen==0{return}copy(m.store[dst:],m.store[src:src+len])")
	exact("opReturn", "offset,size:=scope.Stack.pop(),scope.Stack.pop()ret:=scope.Memory.GetPtr(int64(offset.Uint64()),int64(size.Uint64()))returnret,errStopToken")
	exact("Memory.GetPtr", "ifsize==0{returnnil}iflen(m.store)>int(offset){returnm.store[offset:offset+size]}returnnil")
	for op, fn := range map[string]string{"MSTORE8": "opMstore8", "MCOPY": "opMcopy", "RETURN": "opReturn"} {
		require(text(table[code(op)]["execute"]) == fn, "program dispatch "+op)
	}
	var fees []string
	for _, name := range []string{"PUSH0", "PUSH1", "PUSH2"} {
		n := code(name)
		require(table[n]["dynamicGas"] == nil, "push charge")
		fees = append(fees, fmt.Sprintf("  | %d => some %d", n, amount(text(table[n]["constantGas"]))))
	}
	return "\ndef pushGas : Nat → Option Nat\n" + strings.Join(fees, "\n") + "\n  | _ => none\n" +
		fmt.Sprintf("\ndef storeOp : Nat := %d\ndef copyOp : Nat := %d\ndef returnOp : Nat := %d\n",
			code("MSTORE8"), code("MCOPY"), code("RETURN"))
}

func emitOps() {
	var rows []string
	for opcode, entry := range table {
		if entry["memorySize"] == nil {
			continue
		}
		require(entry["dynamicGas"] != nil, "missing memory fee")
		cost := 0
		if fixed := entry["constantGas"]; fixed != nil {
			cost = amount(text(fixed))
		}
		rows = append(rows, fmt.Sprintf("⟨0x%02x,%d,%s,%s⟩", opcode, cost, shapes(text(entry["memorySize"])), tariff(entry["dynamicGas"])))
	}
	output := "-- Generated from the Ghost opcode table and memory callbacks.\nimport MemTypes\n\nnamespace Ghost.VMMemory\n\ndef ops : List Op := [\n  " + strings.Join(rows, ",\n  ") + "\n]\n" + programFees() + "\nend Ghost.VMMemory\n"
	require(os.WriteFile(filepath.Join(os.Args[2], "MemTable.lean"), []byte(output), 0600) == nil, "table output")
}

func main() {
	stackProjection()
	for _, path := range []string{"core/vm/common.go", "core/vm/gas.go", "core/vm/memory.go", "common/math/integer.go"} {
		load(path)
	}
	arithmetic()
	directFees()
	callFees()
	emitOps()
	file, err := os.Create(filepath.Join(os.Args[2], "MemRules.lean"))
	require(err == nil, "rules output")
	require(template.Must(template.New("memory").Parse(memoryRules)).Execute(file, constants()) == nil, "rules")
	require(file.Close() == nil, "close")
}

const memoryRules = `-- Generated from the memory, gas and interpreter source.
import MemTypes

namespace Ghost.VMMemory

def modulus : Nat := 2^64
def cap : Nat := {{.Cap}}
def linear : Nat := {{.MemoryGas}}
def divisor : Nat := {{.QuadCoeffDiv}}
def maxInit : Nat := {{.MaxInit}}
def logBase : Nat := {{.LogGas}}
def logTopic : Nat := {{.LogTopicGas}}
def logData : Nat := {{.LogDataGas}}
def coldCost : Nat := {{.ColdAccountAccessCostEIP2929}} - {{.WarmStorageReadCostEIP2929}}
def transferCost : Nat := {{.CallValueTransferGas}}
def accountCost : Nat := {{.CallNewAccountGas}}

def low (n : Nat) := n % modulus
def sub64 (x y : Nat) := low (x + modulus - y)

def safeAdd (x y : Nat) : Option Nat :=
  if (x+y) / modulus ≠ 0 then none else some (low (x+y))

def safeMul (x y : Nat) : Option Nat :=
  if (x*y) / modulus ≠ 0 then none else some (low (x*y))

def end64 (offset size : Nat) : Option Nat :=
  if size ≥ modulus then none
  else if size = 0 then some 0
  else if offset ≥ modulus then none
  else
    let n := low (offset + size)
    if n < offset then none else some n

def measure (a : Args) : Shape → Option Nat
  | .region i j => end64 (a i) (a j)
  | .fixed i n => end64 (a i) n
  | .move i j k => end64 (if a j > a i then a j else a i) (a k)
  | .pair i j k l => do
    let x ← end64 (a i) (a j)
    let y ← end64 (a k) (a l)
    return if x > y then x else y

def wordCount (bytes : Nat) : Nat :=
  if bytes > modulus-1-31 then (modulus-1)/32+1 else (bytes+31)/32

def rounded (a : Args) (s : Shape) : Option Nat :=
  (measure a s).bind fun n => safeMul (wordCount n) 32

def rawTotal (words : Nat) :=
  let square := low (words * words)
  let lin := low (words * linear)
  let quad := square / divisor
  low (lin + quad)

def memoryGas (m : Memory) (bytes : Nat) : Option Quote :=
  if bytes = 0 then some ⟨0,m.cache⟩
  else if bytes > cap then none
  else
    let words := wordCount bytes
    if low (words * 32) > m.bytes then
      let price := rawTotal words
      some ⟨sub64 price m.cache,price⟩
    else some ⟨0,m.cache⟩

def resize (m : Memory) (bytes : Nat) :=
  if m.bytes < bytes then {m with bytes := bytes} else m

def resizeData (xs : List UInt8) (bytes : Nat) :=
  if xs.length < bytes then xs ++ List.replicate (bytes-xs.length) 0 else xs

def useGas (gas cost : Nat) := if gas < cost then none else some (gas-cost)

def isCall : Tariff → Bool
  | .invoke _ _ => true
  | _ => false

def upfront (c : Context) (t : Tariff) : Nat :=
  if isCall t && !c.warm then coldCost else 0

def callExtras (a : Args) (c : Context) (transfers creates : Bool) : Nat :=
  if transfers && a 2 ≠ 0 then
    (if creates && c.empty then accountCost else 0) + transferCost
  else 0

def dynamicBase (a : Args) (c : Context) (fee : Nat) : Tariff → Option Nat
  | .plain => some fee
  | .perWord i rate ext => do
    if a i ≥ modulus then none else
      let words ← safeMul (wordCount (a i)) rate
      let base ← safeAdd fee words
      if ext && !c.warm then safeAdd base coldCost else some base
  | .events i topics => do
    if a i ≥ modulus then none else
      let base ← safeAdd fee logBase
      let base ← safeAdd base (low (topics*logTopic))
      let data ← safeMul (a i) logData
      safeAdd base data
  | .init i rate =>
    if a i ≥ modulus || a i > maxInit then none
    else safeAdd fee (low (rate * ((a i + 31)/32)))
  | .invoke transfers creates => safeAdd (callExtras a c transfers creates) fee

def callGas (available base ask : Nat) : Nat :=
  let left := sub64 available base
  let limit := left - left/64
  if ask ≥ modulus || limit < ask then limit else ask

-- The EIP-2929 call wrapper restores a prepaid cold charge only
-- after the inner calculation returns normally.
def settle (m : Memory) (size available pre base : Nat) (call : Bool) (ask : Nat) : Outcome :=
  let child := if call then callGas available base ask else 0
  match safeAdd base child with
  | none => ⟨.outOfGas,available,m,child⟩
  | some inner =>
    let budget := low (available+pre)
    match safeAdd inner pre with
    | none => ⟨.outOfGas,budget,m,child⟩
    | some cost =>
      match useGas budget cost with
      | none => ⟨.outOfGas,budget,m,child⟩
      | some left =>
        let grown := if size > 0 then resize m size else m
        ⟨.enter,left,grown,child⟩

def charge (op : Op) (a : Args) (c : Context) (m : Memory) (gas : Nat) : Outcome :=
  match useGas gas op.constant with
  | none => reject .outOfGas gas m
  | some budget =>
    match rounded a op.shape with
    | none => reject .overflow budget m
    | some size =>
      let pre := upfront c op.tariff
      match useGas budget pre with
      | none => reject .outOfGas budget m
      | some available =>
        match memoryGas m size with
        | none => reject .outOfGas available m
        | some q =>
          let cached := {m with cache := q.cache}
          match dynamicBase a c q.fee op.tariff with
          | none => reject .outOfGas available cached
          | some base => settle cached size available pre base (isCall op.tariff) (a 0)

end Ghost.VMMemory
`
