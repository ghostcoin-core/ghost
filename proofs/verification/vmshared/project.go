// Run the full ordinary handler projector and retain the two shared
// execution callbacks. Reparse the host with the tracer hooks intact.
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

func inherited(name string) bool {
	op := strings.ToUpper(name)
	key := "EVM." + name
	begin := "evm.Config.Tracer.CaptureEnter(" + op + ",caller.Address(),addr,input,gas,"
	s := text(body(key, "varsnapshot=evm.StateDB.Snapshot()", "ifevm.Config.Tracer!=nil{", begin,
		"deferfunc(startGasuint64){evm.Config.Tracer.CaptureExit(ret,startGas-gas,err)}(gas)",
		"contract.SetCallCode(", "run(evm,contract,input,false)", "gas=contract.Gas",
		"evm.StateDB.RevertToSnapshot(snapshot)"))
	require(strings.Count(s, begin) == 1, key)
	if strings.Contains(s, begin+"parent.value.ToBig())") {
		body(key, "parent:=caller.(*Contract)", begin)
		return true
	}
	require(strings.Contains(s, begin+"value.ToBig())"), key)
	return false
}

func main() {
	statefulProjection()
	clear(functions)
	clear(declarations)
	load("core/vm/evm.go")
	load("core/vm/contract.go")
	exact("Contract.SetCallCode", "c.Code=codec.CodeHash=hashc.CodeAddr=addr")
	exact("Contract.Value", "returnc.value")
	outer, inner := inherited("CallCode"), inherited("DelegateCall")
	a, b := code("CALLCODE"), code("DELEGATECALL")
	require(text(table[a]["execute"]) == "opCallCode" && text(table[b]["execute"]) == "opDelegateCall", "shared handlers")
	clear(functions)
	load("core/state/statedb.go")
	load("core/state/state_object.go")
	for _, getter := range []string{"GetState", "GetCommittedState"} {
		exact("StateDB."+getter, "stateObject:=s.getStateObject(addr)ifstateObject!=nil{returnstateObject."+getter+"(hash)}returncommon.Hash{}")
	}
	exact("StateDB.GetCode", "stateObject:=s.getStateObject(addr)ifstateObject!=nil{returnstateObject.Code()}returnnil")
	exact("StateDB.GetRefund", "returns.refund")
	exact("StateDB.GetTransientState", "returns.transientStorage.Get(addr,key)")
	exact("StateDB.SlotInAccessList", "returns.accessList.Contains(addr,slot)")
	exact("StateDB.AddressInAccessList", "returns.accessList.ContainsAddress(addr)")
	exact("stateObject.GetState", "value,dirty:=s.dirtyStorage[key]ifdirty{returnvalue}returns.GetCommittedState(key)")
	out := "-- Generated from the selected handlers and EVM trace callbacks.\nimport CallRules\n\nnamespace Ghost.VMShared\n\n"
	out += fmt.Sprintf("def handlers : List Nat := [%d,%d]\n\n", a, b)
	out += fmt.Sprintf("def inherited (k : VMCalls.Kind) : Bool := if k = .delegate then %t else %t\n\n", inner, outer)
	out += "end Ghost.VMShared\n"
	require(os.WriteFile(filepath.Join(os.Args[2], "SharedTable.lean"), []byte(out), 0600) == nil, "shared table")
}
