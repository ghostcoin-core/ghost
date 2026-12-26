// Build together with the active Ghost instruction and frame projectors.
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
)

func creationNumber(method, pattern string) string {
	matches := regexp.MustCompile(pattern).FindAllStringSubmatch(text(body(method)), -1)
	require(len(matches) == 1, method+" parameter")
	return matches[0][1]
}

func creationHandlers(divisor string) {
	protect := "ifinterpreter.readOnly{returnnil,ErrWriteProtection}"
	region := "offset,size=scope.Stack.pop(),scope.Stack.pop()"
	copyInput := "input=scope.Memory.GetCopy(int64(offset.Uint64()),int64(size.Uint64()))gas=scope.Contract.Gas)"
	gas := "ifinterpreter.evm.ChainConfig().IsEnabled(interpreter.evm.chainConfig.GetEIP150Transition,interpreter.evm.Context.BlockNumber){gas-=gas/" + divisor + "}"
	stack := "stackvalue:=size"
	debit := "scope.Contract.UseGas(gas)"
	failed := "{stackvalue.Clear()interpreter.evm.CallErrorTemp=suberr}"
	done := "else{stackvalue.SetBytes(addr.Bytes())}scope.Stack.push(&stackvalue)scope.Contract.Gas+=returnGas" +
		"ifsuberr==ErrExecutionReverted{interpreter.returnData=resreturnres,nil}interpreter.returnData=nilreturnnil,nil"
	exact("opCreate", protect+"var(value=scope.Stack.pop()"+region+copyInput+gas+stack+debit+
		"res,addr,returnGas,suberr:=interpreter.evm.Create(scope.Contract,input,gas,&value)"+
		"ifinterpreter.evm.ChainConfig().IsEnabled(interpreter.evm.chainConfig.GetEIP2Transition,interpreter.evm.Context.BlockNumber)&&suberr==ErrCodeStoreOutOfGas"+failed+
		"elseifsuberr!=nil&&suberr!=ErrCodeStoreOutOfGas"+failed+done)
	exact("opCreate2", protect+"var(endowment=scope.Stack.pop()"+region+
		"salt=scope.Stack.pop()"+copyInput+gas+debit+stack+
		"res,addr,returnGas,suberr:=interpreter.evm.Create2(scope.Contract,input,gas,&endowment,&salt)"+
		"ifsuberr!=nil"+failed+done)
	exact("EVM.Create", "contractAddr=crypto.CreateAddress(caller.Address(),evm.StateDB.GetNonce(caller.Address()))"+
		"returnevm.create(caller,&codeAndHash{code:code},gas,value,contractAddr,CREATE)")
	exact("EVM.Create2", "codeAndHash:=&codeAndHash{code:code}"+
		"contractAddr=crypto.CreateAddress2(caller.Address(),salt.Bytes32(),codeAndHash.Hash().Bytes())"+
		"returnevm.create(caller,codeAndHash,gas,endowment,contractAddr,CREATE2)")
}

func creationHost(prefix string) {
	enabled := func(name string) string {
		return "evm.ChainConfig().IsEnabled(evm.chainConfig.GetEIP" + name + "Transition,evm.Context.BlockNumber)"
	}
	refuse := func(name string) string { return "{returnnil,common.Address{},gas,Err" + name + "}" }
	exact("EVM.create", "ifevm.depth>int(vars.CallCreateDepth)"+refuse("Depth")+
		"if!evm.Context.CanTransfer(evm.StateDB,caller.Address(),value)"+refuse("InsufficientBalance")+
		"nonce:=evm.StateDB.GetNonce(caller.Address())ifnonce+1<nonce"+refuse("NonceUintOverflow")+
		"evm.StateDB.SetNonce(caller.Address(),nonce+1)"+
		"if"+enabled("2929")+"{evm.StateDB.AddAddressToAccessList(address)}"+
		"contractHash:=evm.StateDB.GetCodeHash(address)"+
		"ifevm.StateDB.GetNonce(address)!=0||(contractHash!=(common.Hash{})&&contractHash!=types.EmptyCodeHash)"+
		"{returnnil,common.Address{},0,ErrContractAddressCollision}"+
		"snapshot:=evm.StateDB.Snapshot()evm.StateDB.CreateAccount(address)"+
		"if"+enabled("161abc")+"{evm.StateDB.SetNonce(address,1)}"+
		"evm.Context.Transfer(evm.StateDB,caller.Address(),address,value)"+
		"contract:=NewContract(caller,AccountRef(address),value,gas)contract.SetCodeOptionalHash(&address,codeAndHash)"+
		"ifevm.Config.Tracer!=nil{ifevm.depth==0{evm.Config.Tracer.CaptureStart(evm,caller.Address(),address,true,codeAndHash.code,gas,value.ToBig())}"+
		"else{evm.Config.Tracer.CaptureEnter(typ,caller.Address(),address,codeAndHash.code,gas,value.ToBig())}}"+
		"ret,err:=run(evm,contract,nil,false)"+
		"iferr==nil&&"+enabled("170")+"&&uint64(len(ret))>vars.MaxCodeSize{err=ErrMaxCodeSizeExceeded}"+
		"iferr==nil&&len(ret)>=1&&ret[0]=="+prefix+"&&"+enabled("3541")+"{err=ErrInvalidCode}"+
		"iferr==nil{createDataGas:=uint64(len(ret))*vars.CreateDataGas"+
		"ifcontract.UseGas(createDataGas){evm.StateDB.SetCode(address,ret)}else{err=ErrCodeStoreOutOfGas}}"+
		"iferr!=nil&&("+enabled("2")+"||err!=ErrCodeStoreOutOfGas){evm.StateDB.RevertToSnapshot(snapshot)"+
		"iferr!=ErrExecutionReverted{contract.UseGas(contract.Gas)}}"+
		"ifevm.Config.Tracer!=nil{ifevm.depth==0{evm.Config.Tracer.CaptureEnd(ret,gas-contract.Gas,err)}"+
		"else{evm.Config.Tracer.CaptureExit(ret,gas-contract.Gas,err)}}returnret,address,contract.Gas,err")
}

func creationState() {
	clear(functions)
	clear(declarations)
	load("core/evm.go")
	exact("CanTransfer", "returndb.GetBalance(addr).Cmp(amount)>=0")
	exact("Transfer", "db.SubBalance(sender,amount)db.AddBalance(recipient,amount)")
	clear(functions)
	load("core/state/statedb.go")
	load("core/state/state_object.go")
	exact("StateDB.CreateAccount", "newObj,prev:=s.createObject(addr)ifprev!=nil{newObj.setBalance(prev.data.Balance)}")
	body("StateDB.createObject", "prev=s.getDeletedStateObject(addr)", "newobj=newObject(s,addr,nil)",
		"ifprev==nil{s.journal.append(createObjectChange{account:&addr})}else{",
		"s.journal.append(resetObjectChange{account:&addr,prev:prev,", "s.setStateObject(newobj)")
	exact("StateDB.SetNonce", "stateObject:=s.getOrNewStateObject(addr)ifstateObject!=nil{stateObject.SetNonce(nonce)}")
	exact("StateDB.SetCode", "stateObject:=s.getOrNewStateObject(addr)ifstateObject!=nil{stateObject.SetCode(crypto.Keccak256Hash(code),code)}")
	exact("stateObject.SetNonce", "s.db.journal.append(nonceChange{account:&s.address,prev:s.data.Nonce})s.setNonce(nonce)")
	exact("stateObject.SetCode", "prevcode:=s.Code()s.db.journal.append(codeChange{account:&s.address,prevhash:s.CodeHash(),prevcode:prevcode})s.setCode(codeHash,code)")
	exact("StateDB.AddAddressToAccessList", "ifs.accessList.AddAddress(addr){s.journal.append(accessListAddAccountChange{&addr})}")
}

func main() {
	flowProjection()
	clear(functions)
	clear(declarations)
	load("core/vm/instructions.go")
	load("core/vm/evm.go")
	load("params/vars/protocol_params.go")
	divisor := creationNumber("opCreate", "gas-=gas/([0-9]+)")
	prefix := creationNumber("EVM.create", "ret\\[0\\]==(0x[0-9a-fA-F]+)")
	creationHandlers(divisor)
	creationHost(prefix)
	row := func(name, op string) int {
		n := code(name)
		require(text(table[n]["execute"]) == op, "creation opcode "+name)
		return n
	}
	const header = "-- Generated from the active creation handlers and protocol parameters.\nimport FlowTrials\n\nnamespace Ghost.VMCreate\n\n"
	out := header + fmt.Sprintf("def plainOp : Nat := %d\ndef saltedOp : Nat := %d\n", row("CREATE", "opCreate"), row("CREATE2", "opCreate2")) +
		fmt.Sprintf("def maximumCode : Nat := %d\ndef deposit : Nat := %d\n", amount("MaxCodeSize"), amount("CreateDataGas")) +
		fmt.Sprintf("def reserveDivisor : Nat := %d\ndef bannedPrefix : UInt8 := 0x%x\n\nend Ghost.VMCreate\n", number(divisor), number(prefix))
	require(os.WriteFile(filepath.Join(os.Args[2], "CreateTable.lean"), []byte(out), 0600) == nil, "creation table")
	creationState()
}
