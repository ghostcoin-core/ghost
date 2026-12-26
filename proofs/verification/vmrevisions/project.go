// Add the ordinary call trace callbacks and transaction prefix to the
// existing VM, call, storage and journal source checks.
package main

func main() {
	sharedProjection()
	clear(functions)
	clear(declarations)
	load("core/state/statedb.go")
	load("core/state/state_object.go")
	exact("StateDB.GetNonce", "stateObject:=s.getStateObject(addr)ifstateObject!=nil{returnstateObject.Nonce()}return0")
	exact("stateObject.Nonce", "returns.data.Nonce")
	exact("StateDB.SetNonce", "stateObject:=s.getOrNewStateObject(addr)ifstateObject!=nil{stateObject.SetNonce(nonce)}")
	exact("stateObject.SetNonce", "s.db.journal.append(nonceChange{account:&s.address,prev:s.data.Nonce})s.setNonce(nonce)")
	exact("stateObject.setNonce", "s.data.Nonce=nonce")
	exact("StateDB.AddRefund", "s.journal.append(refundChange{prev:s.refund})s.refund+=gas")
	exact("StateDB.SubRefund", "s.journal.append(refundChange{prev:s.refund})"+
		"ifgas>s.refund{panic(fmt.Sprintf(\"Refundcounterbelowzero(gas:%d>refund:%d)\",gas,s.refund))}s.refund-=gas")
	clear(functions)
	clear(declarations)
	load("core/state_transition.go")
	body("StateTransition.buyGas", "st.gasRemaining+=st.msg.GasLimit", "st.initialGas=st.msg.GasLimit",
		"mgvalU256,_:=uint256.FromBig(mgval)st.state.SubBalance(st.msg.From,mgvalU256)returnnil")
	body("StateTransition.preCheck", "returnst.buyGas()")
	body("StateTransition.TransitionDb", "iferr:=st.preCheck();err!=nil{returnnil,err}",
		"st.state.Prepare(", "default:st.state.SetNonce(", "st.evm.Call(", "st.refundGas(")
	clear(functions)
	clear(declarations)
	load("core/vm/evm.go")
	load("core/vm/interpreter.go")
	exit := "deferfunc(startGasuint64){evm.Config.Tracer.CaptureExit(ret,startGas-gas,err)}(gas)"
	body("EVM.Call", "snapshot:=evm.StateDB.Snapshot()",
		"evm.Context.Transfer(evm.StateDB,caller.Address(),addr,value)",
		"ifdebug{ifevm.depth==0{evm.Config.Tracer.CaptureStart(evm,caller.Address(),addr,false,input,gas,value.ToBig())"+
			"deferfunc(startGasuint64){evm.Config.Tracer.CaptureEnd(ret,startGas-gas,err)}(gas)"+
			"}else{evm.Config.Tracer.CaptureEnter(CALL,caller.Address(),addr,input,gas,value.ToBig())"+exit+"}}",
		"ret,err=run(evm,contract,input,false)", "evm.StateDB.RevertToSnapshot(snapshot)")
	body("EVM.StaticCall", "varsnapshot=evm.StateDB.Snapshot()", "evm.StateDB.AddBalance(addr,new(uint256.Int))",
		"ifevm.Config.Tracer!=nil{evm.Config.Tracer.CaptureEnter(STATICCALL,caller.Address(),addr,input,gas,nil)"+exit+"}",
		"ret,err=run(evm,contract,input,true)", "evm.StateDB.RevertToSnapshot(snapshot)")
	state := "in.evm.Config.Tracer.CaptureState(pc,op,gasCopy,cost,callContext,in.returnData,in.evm.depth,err)logged=true"
	body("EVMInterpreter.Run", "ifdebug{deferfunc(){iferr!=nil{if!logged{"+
		"in.evm.Config.Tracer.CaptureState(pcCopy,op,gasCopy,cost,callContext,in.returnData,in.evm.depth,err)"+
		"}else{in.evm.Config.Tracer.CaptureFault(pcCopy,op,gasCopy,cost,callContext,in.evm.depth,err)}}}()}",
		"dynamicCost,err=operation.dynamicGas(",
		"iferr!=nil||!contract.UseGas(dynamicCost){returnnil,ErrOutOfGas}",
		"ifdebug{"+state+"}", "mem.Resize(memorySize)", "}elseifdebug{"+state+"}",
		"res,err=operation.execute(&pc,in,callContext)")
}
