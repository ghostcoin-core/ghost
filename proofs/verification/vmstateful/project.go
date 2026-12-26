// Extend the selected instruction projector in the temporary build.
package main

import (
	"fmt"
	"os"
	"path/filepath"
)

func journalOrder() {
	clear(functions)
	clear(declarations)
	load("core/state/statedb.go")
	load("core/state/state_object.go")
	load("core/state/journal.go")
	exact("StateDB.Snapshot", "id:=s.nextRevisionIds.nextRevisionId++"+
		"s.validRevisions=append(s.validRevisions,revision{id,s.journal.length()})returnid")
	body("StateDB.RevertToSnapshot", "idx:=sort.Search(len(s.validRevisions),", "s.validRevisions[i].id>=revid",
		"snapshot:=s.validRevisions[idx].journalIndex", "s.journal.revert(s,snapshot)",
		"s.validRevisions=s.validRevisions[:idx]")
	body("journal.revert", "fori:=len(j.entries)-1;i>=snapshot;i--{", "j.entries[i].revert(statedb)",
		"j.dirties[*addr]--", "j.entries=j.entries[:snapshot]")
	for _, name := range []string{"AddBalance", "SubBalance"} {
		exact("StateDB."+name, "stateObject:=s.getOrNewStateObject(addr)ifstateObject!=nil{stateObject."+name+"(amount)}")
	}
	exact("stateObject.SubBalance", "ifamount.IsZero(){return}s.SetBalance(new(uint256.Int).Sub(s.Balance(),amount))")
	exact("stateObject.AddBalance", "ifamount.IsZero(){ifs.empty(){s.touch()}return}s.SetBalance(new(uint256.Int).Add(s.Balance(),amount))")
	exact("stateObject.SetBalance", "s.db.journal.append(balanceChange{account:&s.address,prev:new(uint256.Int).Set(s.data.Balance)})s.setBalance(amount)")
	exact("stateObject.setBalance", "s.data.Balance=amount")
	exact("StateDB.SetState", "stateObject:=s.getOrNewStateObject(addr)ifstateObject!=nil{stateObject.SetState(key,value)}")
	exact("stateObject.SetState", "prev:=s.GetState(key)ifprev==value{return}"+
		"s.db.journal.append(storageChange{account:&s.address,key:key,prevalue:prev})s.setState(key,value)")
	exact("stateObject.setState", "s.dirtyStorage[key]=value")
	exact("balanceChange.revert", "s.getStateObject(*ch.account).setBalance(ch.prev)")
	exact("storageChange.revert", "s.getStateObject(*ch.account).setState(ch.key,ch.prevalue)")
	exact("transientStorageChange.revert", "s.setTransientState(*ch.account,ch.key,ch.prevalue)")
	exact("refundChange.revert", "s.refund=ch.prev")
	exact("addLogChange.revert", "logs:=s.logs[ch.txhash]iflen(logs)==1{delete(s.logs,ch.txhash)}else{s.logs[ch.txhash]=logs[:len(logs)-1]}s.logSize--")
	exact("accessListAddAccountChange.revert", "s.accessList.DeleteAddress(*ch.address)")
	exact("accessListAddSlotChange.revert", "s.accessList.DeleteSlot(*ch.address,*ch.slot)")
}

func main() {
	flowProjection()
	clear(functions)
	clear(declarations)
	load("core/vm/instructions.go")
	load("core/vm/eips.go")
	load("core/vm/evm.go")
	load("core/vm/interpreter.go")
	load("core/vm/gas_table.go")
	protect := "ifinterpreter.readOnly{returnnil,ErrWriteProtection}"
	pop := "loc:=scope.Stack.pop()val:=scope.Stack.pop()"
	set := "(scope.Contract.Address(),loc.Bytes32(),val.Bytes32())returnnil,nil"
	exact("opSstore", protect+pop+"interpreter.evm.StateDB.SetState"+set)
	exact("opTstore", protect+pop+"interpreter.evm.StateDB.SetTransientState"+set)
	body("makeLog", "returnfunc(", protect, "topics:=make([]common.Hash,size)",
		"interpreter.evm.StateDB.AddLog(")
	body("EVMInterpreter.Run", "ifreadOnly&&!in.readOnly", "GetEIP214Transition",
		"in.readOnly=truedeferfunc(){in.readOnly=false}()", "operation.dynamicGas(", "contract.UseGas(",
		"operation.execute(")
	body("EVM.Call", "snapshot:=evm.StateDB.Snapshot()", "evm.Context.Transfer(evm.StateDB,caller.Address(),addr,value)",
		"ret,err=run(evm,contract,input,false)", "evm.StateDB.RevertToSnapshot(snapshot)",
		"iferr!=ErrExecutionReverted{gas=0}")
	body("EVM.StaticCall", "varsnapshot=evm.StateDB.Snapshot()", "evm.StateDB.AddBalance(addr,",
		"ret,err=run(evm,contract,input,true)", "evm.StateDB.RevertToSnapshot(snapshot)",
		"iferr!=ErrExecutionReverted{gas=0}")
	row := func(name, handler string) int {
		n := code(name)
		require(text(table[n]["execute"]) == handler, "expected "+name)
		return n
	}
	var bytes []int
	bytes = append(bytes, row("SSTORE", "opSstore"), row("TSTORE", "opTstore"))
	for n := 0; n <= 4; n++ {
		bytes = append(bytes, row(fmt.Sprintf("LOG%d", n), fmt.Sprintf("makeLog(%d)", n)))
	}
	clear(functions)
	load("core/evm.go")
	exact("CanTransfer", "returndb.GetBalance(addr).Cmp(amount)>=0")
	exact("Transfer", "db.SubBalance(sender,amount)db.AddBalance(recipient,amount)")
	journalOrder()
	out := "-- Generated from the selected mutable instruction handlers.\nimport FlowTrials\n\nnamespace Ghost.VMStateful\n\n"
	out += fmt.Sprintf("def writes : List Nat := [%d,%d,%d,%d,%d,%d,%d]\n\n", bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6])
	out += "end Ghost.VMStateful\n"
	require(os.WriteFile(filepath.Join(os.Args[2], "StatefulTable.lean"), []byte(out), 0600) == nil, "stateful table")
}
