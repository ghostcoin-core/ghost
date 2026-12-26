// Match the active SSTORE callback and both StateDB counter changes.
package main

import (
	"os"
	"path/filepath"
	"text/template"
)

func emitStore() {
	op := table[code("SSTORE")]
	require(text(op["execute"]) == "opSstore" && op["constantGas"] == nil && text(op["dynamicGas"]) == "gasSStoreEIP3529", "SSTORE dispatch")
	require(text(declarations["gasSStoreEIP3529"]) == "makeGasSStoreFunc(vars.SstoreClearsScheduleRefundEIP3529)", "SSTORE callback")
	require(text(declarations["SstoreClearsScheduleRefundEIP3529"]) == "SstoreResetGasEIP2200-ColdSloadCostEIP2929+TxAccessListStorageKeyGas", "SSTORE clear amount")
	exact("makeGasSStoreFunc", "returnfunc(evm*EVM,contract*Contract,stack*Stack,mem*Memory,memorySizeuint64)(uint64,error){"+
		"ifcontract.Gas<=vars.SstoreSentryGasEIP2200{return0,errors.New(\"notenoughgasforreentrancysentry\")}"+
		"var(y,x=stack.Back(1),stack.peek()slot=common.Hash(x.Bytes32())current=evm.StateDB.GetState(contract.Address(),slot)cost=uint64(0))"+
		"ifaddrPresent,slotPresent:=evm.StateDB.SlotInAccessList(contract.Address(),slot);!slotPresent{"+
		"cost=vars.ColdSloadCostEIP2929evm.StateDB.AddSlotToAccessList(contract.Address(),slot)"+
		"if!addrPresent{panic(\"impossiblecase:addresswasnotpresentinaccesslistduringsstoreop\")}}"+
		"value:=common.Hash(y.Bytes32())ifcurrent==value{returncost+vars.WarmStorageReadCostEIP2929,nil}"+
		"original:=evm.StateDB.GetCommittedState(contract.Address(),x.Bytes32())"+
		"iforiginal==current{iforiginal==(common.Hash{}){returncost+vars.SstoreSetGasEIP2200,nil}"+
		"ifvalue==(common.Hash{}){evm.StateDB.AddRefund(clearingRefund)}"+
		"returncost+(vars.SstoreResetGasEIP2200-vars.ColdSloadCostEIP2929),nil}"+
		"iforiginal!=(common.Hash{}){ifcurrent==(common.Hash{}){evm.StateDB.SubRefund(clearingRefund)}"+
		"elseifvalue==(common.Hash{}){evm.StateDB.AddRefund(clearingRefund)}}"+
		"iforiginal==value{iforiginal==(common.Hash{}){evm.StateDB.AddRefund(vars.SstoreSetGasEIP2200-vars.WarmStorageReadCostEIP2929)}"+
		"else{evm.StateDB.AddRefund((vars.SstoreResetGasEIP2200-vars.ColdSloadCostEIP2929)-vars.WarmStorageReadCostEIP2929)}}"+
		"returncost+vars.WarmStorageReadCostEIP2929,nil}")
	exact("opSstore", "ifinterpreter.readOnly{returnnil,ErrWriteProtection}loc:=scope.Stack.pop()val:=scope.Stack.pop()"+
		"interpreter.evm.StateDB.SetState(scope.Contract.Address(),loc.Bytes32(),val.Bytes32())returnnil,nil")
	data := map[string]int{}
	for _, name := range []string{"SstoreSentryGasEIP2200", "SstoreSetGasEIP2200", "SstoreResetGasEIP2200", "ColdSloadCostEIP2929", "WarmStorageReadCostEIP2929", "TxAccessListStorageKeyGas"} {
		data[name] = amount(name)
	}
	load("core/state/statedb.go")
	exact("StateDB.AddRefund", "s.journal.append(refundChange{prev:s.refund})s.refund+=gas")
	exact("StateDB.SubRefund", "s.journal.append(refundChange{prev:s.refund})ifgas>s.refund{"+
		"panic(fmt.Sprintf(\"Refundcounterbelowzero(gas:%d>refund:%d)\",gas,s.refund))}s.refund-=gas")
	file, err := os.Create(filepath.Join(os.Args[2], "StoreRules.lean"))
	require(err == nil, "store output")
	require(template.Must(template.New("stores").Parse(storeRules)).Execute(file, data) == nil, "store rules")
	require(file.Close() == nil, "close store rules")
}

const storeRules = `-- Generated from Ghost's SSTORE table entry, dynamic calculator and
-- StateDB counter updates.
import CallTypes

namespace Ghost.VMCalls

def sentry : Nat := {{.SstoreSentryGasEIP2200}}
def cleanSet : Nat := {{.SstoreSetGasEIP2200}}
def coldLoad : Nat := {{.ColdSloadCostEIP2929}}
def warmRead : Nat := {{.WarmStorageReadCostEIP2929}}
def cleanReset : Nat := {{.SstoreResetGasEIP2200}} - coldLoad
def clearCredit : Nat := cleanReset + {{.TxAccessListStorageKeyGas}}

structure StoreCharge where
  cost : Nat
  remove : Nat := 0
  add : Nat := 0
  restore : Nat := 0
  deriving DecidableEq, Repr

-- The three counter fields preserve the order of SubRefund and both
-- phases of AddRefund. No-op stores can still incur the cold charge.
def storeQuote (original current value : Nat) (warm : Bool) : StoreCharge :=
  let access := if warm then 0 else coldLoad
  if current = value then { cost := access + warmRead }
  else if original = current then
    if original = 0 then { cost := access + cleanSet }
    else { cost := access + cleanReset, add := if value = 0 then clearCredit else 0 }
  else
    let remove := if original ≠ 0 ∧ current = 0 then clearCredit else 0
    let add := if original ≠ 0 ∧ current ≠ 0 ∧ value = 0 then clearCredit else 0
    let restore := if original = value then
      if original = 0 then cleanSet - warmRead else cleanReset - warmRead
      else 0
    ⟨access + warmRead,remove,add,restore⟩

def checkStore (gas original current value : Nat) (warm : Bool) : Option StoreCharge :=
  if gas ≤ sentry then none else some (storeQuote original current value warm)

-- None represents the underflow guard. Later additions are uint64.
def StoreCharge.update (q : StoreCharge) (counter : Nat) : Option Nat :=
  if q.remove > counter then none
  else some (VMMemory.low (VMMemory.low (counter - q.remove + q.add) + q.restore))

end Ghost.VMCalls
`
