// Reuse the Ghost interpreter, memory and call projections. Check the
// complete handler bodies for each additional value or control effect.
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

var flatHandlers = map[string]string{
	"opAdd": "add", "opMul": "mul", "opSub": "sub", "opDiv": "div", "opMod": "mod",
	"opLt": "lt", "opGt": "gt", "opEq": "eq", "opIszero": "iszero",
	"opAnd": "and", "opOr": "or", "opXor": "xor", "opNot": "not",
	"opByte": "byte", "opSHL": "shl", "opSHR": "shr",
	"opCallValue": "callValue", "opCallDataSize": "inputSize", "opCallDataLoad": "inputWord", "opCodeSize": "codeSize",
	"opPop": "stack", "opJump": "jump", "opJumpi": "jumpi", "opPc": "pc", "opMsize": "msize", "opGas": "gas",
	"opJumpdest": "stack", "opTload": "tload", "opTstore": "tstore",
	"opPush0": "stack", "opPush1": "stack",
}

var wordHandlers = map[string]string{
	"opSdiv": "sdiv", "opSmod": "smod", "opAddmod": "addmod", "opMulmod": "mulmod",
	"opSignExtend": "signExtend", "opSlt": "slt", "opSgt": "sgt", "opSAR": "sar",
}

var contextHandlers = map[string]string{
	"opAddress": "address", "opOrigin": "origin", "opCaller": "caller",
	"opGasprice": "gasPrice", "opReturnDataSize": "returnSize", "opBlockhash": "blockHash",
	"opCoinbase": "coinbase", "opTimestamp": "timestamp", "opNumber": "number", "opDifficulty": "difficulty",
	"opGasLimit": "gasLimit", "opChainID": "chainID", "opSelfBalance": "selfBalance", "opBaseFee": "baseFee",
}

var accountHandlers = map[string]string{
	"opBalance": "balance", "opExtCodeSize": "size", "opExtCodeHash": "hash",
}

var memHandlers = map[string]string{
	"opKeccak256":      "digest",
	"opExtCodeCopy":    "extCopy",
	"opReturnDataCopy": "returnCopy",
	"makeLog(0)":       "log0", "makeLog(1)": "log1", "makeLog(2)": "log2", "makeLog(3)": "log3", "makeLog(4)": "log4",
	"opMload": "load", "opMstore": "store", "opMstore8": "store8", "opMcopy": "move",
	"opCallDataCopy": "dataCopy", "opCodeCopy": "codeCopy", "opReturn": "ret", "opRevert": "revert",
}

func control() {
	exact("EVM.Cancel", "evm.abort.Store(true)")
	exact("EVM.Cancelled", "returnevm.abort.Load()")
	exact("opStop", "returnnil,errStopToken")
	exact("opUndefined", "returnnil,&ErrInvalidOpCode{opcode:OpCode(scope.Contract.Code[*pc])}")
	exact("opJumpdest", "returnnil,nil")
	exact("opPop", "scope.Stack.pop()returnnil,nil")
	exact("opPc", "scope.Stack.push(new(uint256.Int).SetUint64(*pc))returnnil,nil")
	exact("opGas", "scope.Stack.push(new(uint256.Int).SetUint64(scope.Contract.Gas))returnnil,nil")
	exact("opMsize", "scope.Stack.push(new(uint256.Int).SetUint64(uint64(scope.Memory.Len())))returnnil,nil")
	exact("opCodeSize", "scope.Stack.push(new(uint256.Int).SetUint64(uint64(len(scope.Contract.Code))))returnnil,nil")
	exact("opCallValue", "scope.Stack.push(scope.Contract.value)returnnil,nil")
	exact("opCallDataSize", "scope.Stack.push(new(uint256.Int).SetUint64(uint64(len(scope.Contract.Input))))returnnil,nil")
	exact("opCallDataLoad", "x:=scope.Stack.peek()ifoffset,overflow:=x.Uint64WithOverflow();!overflow{"+
		"data:=getData(scope.Contract.Input,offset,32)x.SetBytes(data)}else{x.Clear()}returnnil,nil")
	exact("opJump", "ifinterpreter.evm.abort.Load(){returnnil,errStopToken}pos:=scope.Stack.pop()"+
		"if!scope.Contract.validJumpdest(&pos){returnnil,ErrInvalidJump}*pc=pos.Uint64()-1returnnil,nil")
	exact("opJumpi", "ifinterpreter.evm.abort.Load(){returnnil,errStopToken}pos,cond:=scope.Stack.pop(),scope.Stack.pop()"+
		"if!cond.IsZero(){if!scope.Contract.validJumpdest(&pos){returnnil,ErrInvalidJump}*pc=pos.Uint64()-1}returnnil,nil")
	body("EVMInterpreter.Run", "in.returnData=niliflen(contract.Code)==0{returnnil,nil}",
		"in.evm.CallGasTemp=0op=contract.GetOp(pc)", "operation:=in.table[op]cost=operation.constantGas",
		"if!contract.UseGas(cost){returnnil,ErrOutOfGas}",
		"iferr!=nil||!contract.UseGas(dynamicCost){returnnil,ErrOutOfGas}",
		"res,err=operation.execute(&pc,in,callContext)iferr!=nil{break}pc++}iferr==errStopToken{err=nil}returnres,err}")
}

func values() {
	for _, op := range []string{"Add", "Mul", "Sub", "Div", "Mod", "And", "Or", "Xor"} {
		exact("op"+op, "x,y:=scope.Stack.pop(),scope.Stack.peek()y."+op+"(&x,y)returnnil,nil")
	}
	for _, op := range []string{"Lt", "Gt", "Eq"} {
		exact("op"+op, "x,y:=scope.Stack.pop(),scope.Stack.peek()ifx."+op+"(y){y.SetOne()}else{y.Clear()}returnnil,nil")
	}
	exact("opIszero", "x:=scope.Stack.peek()ifx.IsZero(){x.SetOne()}else{x.Clear()}returnnil,nil")
	exact("opNot", "x:=scope.Stack.peek()x.Not(x)returnnil,nil")
	exact("opByte", "th,val:=scope.Stack.pop(),scope.Stack.peek()val.Byte(&th)returnnil,nil")
	for _, dir := range []string{"L", "R"} {
		exact("opSH"+dir, "shift,value:=scope.Stack.pop(),scope.Stack.peek()ifshift.LtUint64(256){value."+dir+
			"sh(value,uint(shift.Uint64()))}else{value.Clear()}returnnil,nil")
	}
}

func scalarHandlers() {
	exact("opSdiv", "x,y:=scope.Stack.pop(),scope.Stack.peek()y.SDiv(&x,y)returnnil,nil")
	exact("opSmod", "x,y:=scope.Stack.pop(),scope.Stack.peek()y.SMod(&x,y)returnnil,nil")
	exact("opAddmod", "x,y,z:=scope.Stack.pop(),scope.Stack.pop(),scope.Stack.peek()ifz.IsZero(){z.Clear()}else{z.AddMod(&x,&y,z)}returnnil,nil")
	exact("opMulmod", "x,y,z:=scope.Stack.pop(),scope.Stack.pop(),scope.Stack.peek()z.MulMod(&x,&y,z)returnnil,nil")
	exact("opSignExtend", "back,num:=scope.Stack.pop(),scope.Stack.peek()num.ExtendSign(num,&back)returnnil,nil")
	for _, cmp := range []string{"Slt", "Sgt"} {
		exact("op"+cmp, "x,y:=scope.Stack.pop(),scope.Stack.peek()ifx."+cmp+"(y){y.SetOne()}else{y.Clear()}returnnil,nil")
	}
	exact("opSAR", "shift,value:=scope.Stack.pop(),scope.Stack.peek()ifshift.GtUint64(256){"+
		"ifvalue.Sign()>=0{value.Clear()}else{value.SetAllOne()}returnnil,nil}"+
		"n:=uint(shift.Uint64())value.SRsh(value,n)returnnil,nil")
}

func environment() {
	exact("Contract.Caller", "returnc.CallerAddress")
	exact("Contract.Address", "returnc.self.Address()")
	exact("AccountRef.Address", "return(common.Address)(ar)")
	exact("EVM.Reset", "evm.TxContext=txCtxevm.StateDB=statedbevm.unverifiable=nil")
	exact("StateDB.GetBalance", "stateObject:=s.getStateObject(addr)ifstateObject!=nil{returnstateObject.Balance()}returncommon.U2560")
	for op, source := range map[string]string{
		"Address": "scope.Contract.Address()", "Caller": "scope.Contract.Caller()",
		"Origin": "interpreter.evm.Origin", "Coinbase": "interpreter.evm.Context.Coinbase",
	} {
		exact("op"+op, "scope.Stack.push(new(uint256.Int).SetBytes("+source+".Bytes()))returnnil,nil")
	}
	for op, source := range map[string]string{
		"Number": "interpreter.evm.Context.BlockNumber", "Difficulty": "interpreter.evm.Context.Difficulty",
		"Gasprice": "interpreter.evm.GasPrice",
	} {
		exact("op"+op, "v,_:=uint256.FromBig("+source+")scope.Stack.push(v)returnnil,nil")
	}
	exact("opReturnDataSize", "scope.Stack.push(new(uint256.Int).SetUint64(uint64(len(interpreter.returnData))))returnnil,nil")
	exact("opBlockhash", "num:=scope.Stack.peek()num64,overflow:=num.Uint64WithOverflow()ifoverflow{num.Clear()returnnil,nil}"+
		"varupper,loweruint64upper=interpreter.evm.Context.BlockNumber.Uint64()ifupper<257{lower=0}else{lower=upper-256}"+
		"ifnum64>=lower&&num64<upper{num.SetBytes(interpreter.evm.Context.GetHash(num64).Bytes())}else{num.Clear()}returnnil,nil")
	exact("opTimestamp", "scope.Stack.push(new(uint256.Int).SetUint64(interpreter.evm.Context.Time))returnnil,nil")
	exact("opGasLimit", "scope.Stack.push(new(uint256.Int).SetUint64(interpreter.evm.Context.GasLimit))returnnil,nil")
	exact("opChainID", "chainId,_:=uint256.FromBig(interpreter.evm.chainConfig.GetChainID())scope.Stack.push(chainId)returnnil,nil")
	exact("opSelfBalance", "balance:=interpreter.evm.StateDB.GetBalance(scope.Contract.Address())scope.Stack.push(balance)returnnil,nil")
	exact("opBaseFee", "baseFee,_:=uint256.FromBig(interpreter.evm.Context.BaseFee)scope.Stack.push(baseFee)returnnil,nil")
}

func data() {
	exact("getData", "length:=uint64(len(data))ifstart>length{start=length}end:=start+sizeifend>length{end=length}"+
		"returncommon.RightPadBytes(data[start:end],int(size))")
	exact("opMload", "v:=scope.Stack.peek()offset:=int64(v.Uint64())v.SetBytes(scope.Memory.GetPtr(offset,32))returnnil,nil")
	exact("opMstore", "mStart,val:=scope.Stack.pop(),scope.Stack.pop()scope.Memory.Set32(mStart.Uint64(),&val)returnnil,nil")
	exact("Memory.Set32", "ifoffset+32>uint64(len(m.store)){panic(\"invalidmemory:storeempty\")}b32:=val.Bytes32()copy(m.store[offset:],b32[:])")
	exact("opRevert", "offset,size:=scope.Stack.pop(),scope.Stack.pop()ret:=scope.Memory.GetPtr(int64(offset.Uint64()),int64(size.Uint64()))"+
		"interpreter.returnData=retreturnret,ErrExecutionReverted")
	exact("opCallDataCopy", "var(memOffset=scope.Stack.pop()dataOffset=scope.Stack.pop()length=scope.Stack.pop())"+
		"dataOffset64,overflow:=dataOffset.Uint64WithOverflow()ifoverflow{dataOffset64=0xffffffffffffffff}"+
		"memOffset64:=memOffset.Uint64()length64:=length.Uint64()scope.Memory.Set(memOffset64,length64,getData(scope.Contract.Input,dataOffset64,length64))returnnil,nil")
	exact("opCodeCopy", "var(memOffset=scope.Stack.pop()codeOffset=scope.Stack.pop()length=scope.Stack.pop())"+
		"uint64CodeOffset,overflow:=codeOffset.Uint64WithOverflow()ifoverflow{uint64CodeOffset=math.MaxUint64}"+
		"codeCopy:=getData(scope.Contract.Code,uint64CodeOffset,length.Uint64())scope.Memory.Set(memOffset.Uint64(),length.Uint64(),codeCopy)returnnil,nil")
	exact("opSload", "loc:=scope.Stack.peek()hash:=common.Hash(loc.Bytes32())val:=interpreter.evm.StateDB.GetState(scope.Contract.Address(),hash)loc.SetBytes(val.Bytes())returnnil,nil")
	exact("opTload", "loc:=scope.Stack.peek()hash:=common.Hash(loc.Bytes32())val:=interpreter.evm.StateDB.GetTransientState(scope.Contract.Address(),hash)loc.SetBytes(val.Bytes())returnnil,nil")
	exact("opTstore", "ifinterpreter.readOnly{returnnil,ErrWriteProtection}loc:=scope.Stack.pop()val:=scope.Stack.pop()"+
		"interpreter.evm.StateDB.SetTransientState(scope.Contract.Address(),loc.Bytes32(),val.Bytes32())returnnil,nil")
	exact("gasSLoadEIP2929", "loc:=stack.peek()slot:=common.Hash(loc.Bytes32())"+
		"if_,slotPresent:=evm.StateDB.SlotInAccessList(contract.Address(),slot);!slotPresent{evm.StateDB.AddSlotToAccessList(contract.Address(),slot)returnvars.ColdSloadCostEIP2929,nil}"+
		"returnvars.WarmStorageReadCostEIP2929,nil")
}

func dynamicWords() {
	exact("opExp", "base,exponent:=scope.Stack.pop(),scope.Stack.peek()exponent.Exp(&base,exponent)returnnil,nil")
	exact("gasExpEIP158", "expByteLen:=uint64((stack.data[stack.len()-2].BitLen()+7)/8)"+
		"var(gas=expByteLen*vars.ExpByteEIP158overflowbool)ifgas,overflow=math.SafeAdd(gas,vars.ExpGas);"+
		"overflow{return0,ErrGasUintOverflow}returngas,nil")
	// Check the interface and data flow only. The hash callback is opaque.
	exact("opKeccak256", "offset,size:=scope.Stack.pop(),scope.Stack.peek()"+
		"data:=scope.Memory.GetPtr(int64(offset.Uint64()),int64(size.Uint64()))"+
		"ifinterpreter.hasher==nil{interpreter.hasher=crypto.NewKeccakState()}else{interpreter.hasher.Reset()}"+
		"interpreter.hasher.Write(data)interpreter.hasher.Read(interpreter.hasherBuf[:])"+
		"evm:=interpreter.evmifevm.Config.EnablePreimageRecording{evm.StateDB.AddPreimage(interpreter.hasherBuf,data)}"+
		"size.SetBytes(interpreter.hasherBuf[:])returnnil,nil")
	exact("Memory.GetPtr", "ifsize==0{returnnil}iflen(m.store)>int(offset){returnm.store[offset:offset+size]}returnnil")
}

func accountReads() {
	exact("opBalance", "slot:=scope.Stack.peek()address:=common.Address(slot.Bytes20())"+
		"slot.Set(interpreter.evm.StateDB.GetBalance(address))returnnil,nil")
	exact("opExtCodeSize", "slot:=scope.Stack.peek()slot.SetUint64(uint64(interpreter.evm.StateDB.GetCodeSize(slot.Bytes20())))returnnil,nil")
	exact("opExtCodeHash", "slot:=scope.Stack.peek()address:=common.Address(slot.Bytes20())"+
		"ifinterpreter.evm.StateDB.Empty(address){slot.Clear()}else{slot.SetBytes(interpreter.evm.StateDB.GetCodeHash(address).Bytes())}returnnil,nil")
	exact("opExtCodeCopy", "var(stack=scope.Stacka=stack.pop()memOffset=stack.pop()codeOffset=stack.pop()length=stack.pop())"+
		"uint64CodeOffset,overflow:=codeOffset.Uint64WithOverflow()ifoverflow{uint64CodeOffset=math.MaxUint64}"+
		"addr:=common.Address(a.Bytes20())codeCopy:=getData(interpreter.evm.StateDB.GetCode(addr),uint64CodeOffset,length.Uint64())"+
		"scope.Memory.Set(memOffset.Uint64(),length.Uint64(),codeCopy)returnnil,nil")
	exact("gasEip2929AccountCheck", "addr:=common.Address(stack.peek().Bytes20())if!evm.StateDB.AddressInAccessList(addr){"+
		"evm.StateDB.AddAddressToAccessList(addr)returnvars.ColdAccountAccessCostEIP2929-vars.WarmStorageReadCostEIP2929,nil}return0,nil")
	exact("gasExtCodeCopyEIP2929", "gas,err:=gasExtCodeCopy(evm,contract,stack,mem,memorySize)iferr!=nil{return0,err}"+
		"addr:=common.Address(stack.peek().Bytes20())if!evm.StateDB.AddressInAccessList(addr){evm.StateDB.AddAddressToAccessList(addr)"+
		"varoverflowboolifgas,overflow=math.SafeAdd(gas,vars.ColdAccountAccessCostEIP2929-vars.WarmStorageReadCostEIP2929);overflow{"+
		"return0,ErrGasUintOverflow}returngas,nil}returngas,nil")
	exact("StateDB.GetBalance", "stateObject:=s.getStateObject(addr)ifstateObject!=nil{returnstateObject.Balance()}returncommon.U2560")
	exact("StateDB.GetCodeSize", "stateObject:=s.getStateObject(addr)ifstateObject!=nil{returnstateObject.CodeSize()}return0")
	exact("StateDB.GetCode", "stateObject:=s.getStateObject(addr)ifstateObject!=nil{returnstateObject.Code()}returnnil")
	exact("StateDB.GetCodeHash", "stateObject:=s.getStateObject(addr)ifstateObject!=nil{returncommon.BytesToHash(stateObject.CodeHash())}returncommon.Hash{}")
	exact("StateDB.Empty", "so:=s.getStateObject(addr)returnso==nil||so.empty()")
	exact("StateDB.AddressInAccessList", "returns.accessList.ContainsAddress(addr)")
	exact("StateDB.AddAddressToAccessList", "ifs.accessList.AddAddress(addr){s.journal.append(accessListAddAccountChange{&addr})}")
	load("core/state/access_list.go")
	load("core/state/state_object.go")
	exact("accessList.ContainsAddress", "_,ok:=al.addresses[address]returnok")
	exact("accessList.AddAddress", "if_,present:=al.addresses[address];present{returnfalse}al.addresses[address]=-1returntrue")
	exact("stateObject.empty", "returns.data.Nonce==0&&s.data.Balance.IsZero()&&bytes.Equal(s.data.CodeHash,types.EmptyCodeHash.Bytes())")
}

func releaseRules() {
	require(text(declarations["gasSelfdestructEIP3529"]) == "makeSelfdestructGasFn(false)", "SELFDESTRUCT refund")
	exact("makeSelfdestructGasFn", "gasFunc:=func(evm*EVM,contract*Contract,stack*Stack,mem*Memory,memorySizeuint64)(uint64,error){"+
		"var(gasuint64address=common.Address(stack.peek().Bytes20()))"+
		"if!evm.StateDB.AddressInAccessList(address){evm.StateDB.AddAddressToAccessList(address)gas=vars.ColdAccountAccessCostEIP2929}"+
		"ifevm.StateDB.Empty(address)&&evm.StateDB.GetBalance(contract.Address()).Sign()!=0{gas+=vars.CreateBySelfdestructGas}"+
		"ifrefundsEnabled&&!evm.StateDB.HasSelfDestructed(contract.Address()){evm.StateDB.AddRefund(vars.SelfdestructRefundGas)}"+
		"returngas,nil}returngasFunc")
	exact("opSelfdestruct6780", "ifinterpreter.readOnly{returnnil,ErrWriteProtection}beneficiary:=scope.Stack.pop()"+
		"balance:=interpreter.evm.StateDB.GetBalance(scope.Contract.Address())"+
		"iferr:=checkPolicyBeneficiary(interpreter.evm,beneficiary.Bytes20(),balance);err!=nil{returnnil,err}"+
		"interpreter.evm.StateDB.SubBalance(scope.Contract.Address(),balance)"+
		"interpreter.evm.StateDB.AddBalance(beneficiary.Bytes20(),balance)"+
		"interpreter.evm.StateDB.Selfdestruct6780(scope.Contract.Address())"+
		"iftracer:=interpreter.evm.Config.Tracer;tracer!=nil{"+
		"tracer.CaptureEnter(SELFDESTRUCT,scope.Contract.Address(),beneficiary.Bytes20(),[]byte{},0,balance.ToBig())"+
		"tracer.CaptureExit([]byte{},0,nil)}returnnil,errStopToken")
	exact("checkPolicyBeneficiary", "if!balance.IsZero()&&ghost.IsRegisteredPolicy(evm.StateDB,beneficiary){returnErrPolicyValue}returnnil")
	exact("StateDB.Selfdestruct6780", "stateObject:=s.getStateObject(addr)ifstateObject==nil{return}ifstateObject.created{s.SelfDestruct(addr)}")
	exact("StateDB.getOrNewStateObject", "stateObject:=s.getStateObject(addr)ifstateObject==nil{stateObject,_=s.createObject(addr)}returnstateObject")
	for _, name := range []string{"SubBalance", "AddBalance"} {
		exact("StateDB."+name, "stateObject:=s.getOrNewStateObject(addr)ifstateObject!=nil{stateObject."+name+"(amount)}")
	}
	exact("stateObject.AddBalance", "ifamount.IsZero(){ifs.empty(){s.touch()}return}s.SetBalance(new(uint256.Int).Add(s.Balance(),amount))")
	exact("stateObject.SubBalance", "ifamount.IsZero(){return}s.SetBalance(new(uint256.Int).Sub(s.Balance(),amount))")
	exact("stateObject.SetBalance", "s.db.journal.append(balanceChange{account:&s.address,prev:new(uint256.Int).Set(s.data.Balance)})s.setBalance(amount)")
	exact("stateObject.setBalance", "s.data.Balance=amount")
}

func receiptsAndReturnData() {
	exact("opReturnDataCopy", "var(memOffset=scope.Stack.pop()dataOffset=scope.Stack.pop()length=scope.Stack.pop())"+
		"offset64,overflow:=dataOffset.Uint64WithOverflow()ifoverflow{returnnil,ErrReturnDataOutOfBounds}"+
		"varend=dataOffsetend.Add(&dataOffset,&length)end64,overflow:=end.Uint64WithOverflow()"+
		"ifoverflow||uint64(len(interpreter.returnData))<end64{returnnil,ErrReturnDataOutOfBounds}"+
		"scope.Memory.Set(memOffset.Uint64(),length.Uint64(),interpreter.returnData[offset64:end64])returnnil,nil")
	exact("makeLog", "returnfunc(pc*uint64,interpreter*EVMInterpreter,scope*ScopeContext)([]byte,error){"+
		"ifinterpreter.readOnly{returnnil,ErrWriteProtection}topics:=make([]common.Hash,size)"+
		"stack:=scope.StackmStart,mSize:=stack.pop(),stack.pop()fori:=0;i<size;i++{addr:=stack.pop()topics[i]=addr.Bytes32()}"+
		"d:=scope.Memory.GetCopy(int64(mStart.Uint64()),int64(mSize.Uint64()))"+
		"interpreter.evm.StateDB.AddLog(&types.Log{Address:scope.Contract.Address(),Topics:topics,Data:d,"+
		"BlockNumber:interpreter.evm.Context.BlockNumber.Uint64()})returnnil,nil}")
	exact("Memory.GetCopy", "ifsize==0{returnnil}iflen(m.store)>int(offset){cpy=make([]byte,size)copy(cpy,m.store[offset:offset+size])return}return")
	exact("StateDB.AddLog", "s.journal.append(addLogChange{txhash:s.thash})log.TxHash=s.thashlog.TxIndex=uint(s.txIndex)"+
		"log.Index=s.logSizes.logs[s.thash]=append(s.logs[s.thash],log)s.logSize++")
	exact("StateDB.GetLogs", "logs:=s.logs[hash]for_,l:=rangelogs{l.BlockNumber=blockNumberl.BlockHash=blockHash}returnlogs")
	body("StateDB.Finalise", "s.clearJournalAndRefund()")
}

func receiptPath() {
	exact("StateDB.GetRefund", "returns.refund")
	exact("StateDB.GetTransientState", "returns.transientStorage.Get(addr,key)")
	exact("StateDB.SetTransientState", "prev:=s.GetTransientState(addr,key)ifprev==value{return}"+
		"s.journal.append(transientStorageChange{account:&addr,key:key,prevalue:prev})s.setTransientState(addr,key,value)")
	exact("StateDB.setTransientState", "s.transientStorage.Set(addr,key,value)")
	exact("StateDB.AddSlotToAccessList", "addrMod,slotMod:=s.accessList.AddSlot(addr,slot)"+
		"ifaddrMod{s.journal.append(accessListAddAccountChange{&addr})}"+
		"ifslotMod{s.journal.append(accessListAddSlotChange{address:&addr,slot:&slot})}")
	exact("StateDB.Prepare", "ifeip2930{al:=newAccessList()s.accessList=alal.AddAddress(sender)"+
		"ifdst!=nil{al.AddAddress(*dst)}for_,addr:=rangeprecompiles{al.AddAddress(addr)}"+
		"for_,el:=rangelist{al.AddAddress(el.Address)for_,key:=rangeel.StorageKeys{al.AddSlot(el.Address,key)}}"+
		"ifeip3651{al.AddAddress(coinbase)}}s.transientStorage=newTransientStorage()")
	// The remaining packages have their own namespaces (both core and vm define toWordSize).
	clear(functions)
	clear(declarations)
	load("core/state_transition.go")
	load("core/state_processor.go")
	load("core/evm.go")
	body("NewEVMBlockContext", "else{beneficiary=*author}", "baseFee=new(big.Int).Set(header.BaseFee)",
		"GetHash:GetHashFn(header,chain),Coinbase:beneficiary,BlockNumber:new(big.Int).Set(header.Number),"+
			"Time:header.Time,Difficulty:new(big.Int).Set(header.Difficulty),BaseFee:baseFee,BlobBaseFee:blobBaseFee,GasLimit:header.GasLimit")
	body("NewEVMTxContext", "Origin:msg.From,GasPrice:new(big.Int).Set(msg.GasPrice)", "returnctx")
	exact("GetHashFn", "varcache[]common.Hashreturnfunc(nuint64)common.Hash{ifref.Number.Uint64()<=n{returncommon.Hash{}}"+
		"iflen(cache)==0{cache=append(cache,ref.ParentHash)}ifidx:=ref.Number.Uint64()-n-1;idx<uint64(len(cache)){returncache[idx]}"+
		"lastKnownHash:=cache[len(cache)-1]lastKnownNumber:=ref.Number.Uint64()-uint64(len(cache))"+
		"for{header:=chain.GetHeader(lastKnownHash,lastKnownNumber)ifheader==nil{break}cache=append(cache,header.ParentHash)"+
		"lastKnownHash=header.ParentHashlastKnownNumber=header.Number.Uint64()-1ifn==lastKnownNumber{returnlastKnownHash}}returncommon.Hash{}}")
	exact("ExecutionResult.Failed", "returnresult.Err!=nil")
	body("StateTransition.TransitionDb", "st.gasRemaining-=gas",
		"st.state.Prepare(eip2930f,eip3651f,msg.From,st.evm.Context.Coinbase,msg.To,st.evm.ActivePrecompiles(),msg.AccessList)",
		"default:st.state.SetNonce(msg.From,st.state.GetNonce(sender.Address())+1)"+
			"ret,st.gasRemaining,vmerr=st.evm.Call(sender,st.to(),msg.Data,st.gasRemaining,value)",
		"gasRefund=st.refundGas(vars.RefundQuotientEIP3529)",
		"return&ExecutionResult{UsedGas:st.gasUsed(),RefundedGas:gasRefund,Err:vmerr,ReturnData:ret},nil")
	body("applyTransaction", "result,err:=ApplyMessage(evm,msg,gp)iferr!=nil{returnnil,err}",
		"ifconfig.IsEnabled(config.GetEIP658Transition,blockNumber){statedb.Finalise(eip161d)}",
		"*usedGas+=result.UsedGasreceipt:=&types.Receipt{Type:tx.Type(),PostState:root,CumulativeGasUsed:*usedGas}"+
			"ifresult.Failed(){receipt.Status=types.ReceiptStatusFailed}else{receipt.Status=types.ReceiptStatusSuccessful}"+
			"receipt.TxHash=tx.Hash()receipt.GasUsed=result.UsedGas")
	body("applyTransaction", "receipt.Logs=statedb.GetLogs(tx.Hash(),blockNumber.Uint64(),blockHash)",
		"receipt.TransactionIndex=uint(statedb.TxIndex())")
	clear(functions)
	clear(declarations)
	load("core/types/receipt.go")
	require(amount("ReceiptStatusFailed") == 0 && amount("ReceiptStatusSuccessful") == 1, "receipt statuses")
}

func emitFlow() {
	var rows, mem []string
	var releaseBase int
	for n, row := range table {
		if row == nil {
			rows = append(rows, ".invalid")
			continue
		}
		handler := text(row["execute"])
		cost := 0
		if fixed := row["constantGas"]; fixed != nil && text(fixed) != "0" {
			cost = amount(text(fixed))
		}
		var op string
		switch {
		case strings.HasPrefix(handler, "makePush("), strings.HasPrefix(handler, "makeDup("), strings.HasPrefix(handler, "makeSwap("):
			op = ".stack"
		case flatHandlers[handler] != "":
			op = "." + flatHandlers[handler]
		case wordHandlers[handler] != "":
			op = "(.scalar ." + wordHandlers[handler] + ")"
		case contextHandlers[handler] != "":
			op = "(.source ." + contextHandlers[handler] + ")"
		}
		// The call projector has already checked these exact rows, prices,
		// sizes and host implementations. Reuse its recovered opcodes.
		for _, m := range methods {
			if handler == "op"+m.method {
				require(n == code(strings.ToUpper(m.method)) && cost == amount("vars.WarmStorageReadCostEIP2929"),
					"invoke row "+m.method)
				op = ".invoke ." + m.kind
			}
		}
		if strings.HasPrefix(op, ".invoke ") {
			rows = append(rows, op)
			continue
		}
		if op != "" {
			require(row["dynamicGas"] == nil && row["memorySize"] == nil, "flat price "+handler)
			rows = append(rows, fmt.Sprintf(".plain %s %d", op, cost))
			continue
		}
		if query, ok := accountHandlers[handler]; ok {
			require(cost == amount("vars.WarmStorageReadCostEIP2929") && text(row["dynamicGas"]) == "gasEip2929AccountCheck" && row["memorySize"] == nil, "account price "+handler)
			rows = append(rows, ".inspect ."+query)
			continue
		}
		if kind, ok := memHandlers[handler]; ok {
			rows = append(rows, ".sized ."+kind)
			mem = append(mem, fmt.Sprintf("  | .%s => ⟨%d,%d,%s,%s⟩", kind, n, cost, shapes(text(row["memorySize"])), tariff(row["dynamicGas"])))
			continue
		}
		switch handler {
		case "opSelfdestruct6780":
			require(n == 255 && text(row["dynamicGas"]) == "gasSelfdestructEIP3529" && row["memorySize"] == nil, "SELFDESTRUCT price")
			releaseBase = cost
			rows = append(rows, ".release")
		case "opExp":
			require(cost == 0 && text(row["dynamicGas"]) == "gasExpEIP158" && row["memorySize"] == nil, "EXP price")
			rows = append(rows, ".exponent")
		case "opStop":
			require(cost == 0 && row["dynamicGas"] == nil, "STOP price")
			rows = append(rows, ".stop")
		case "opSload":
			require(cost == 0 && text(row["dynamicGas"]) == "gasSLoadEIP2929", "SLOAD price")
			rows = append(rows, ".load")
		case "opSstore":
			rows = append(rows, ".store")
		default:
			rows = append(rows, ".outside")
		}
	}
	var lines []string
	for start := 0; start < len(rows); start += 8 {
		lines = append(lines, "  "+strings.Join(rows[start:start+8], ", "))
	}
	output := "-- Generated from the active Ghost instruction table.\nimport FlowTypes\n\nnamespace Ghost.VMFlow\n\n" +
		"def instructions : List Instruction := [\n" + strings.Join(lines, ",\n") + "\n]\n\n" +
		"def decode (op : Nat) : Instruction := instructions[op]?.getD .outside\n\n" +
		fmt.Sprintf("def releaseBase : Nat := %d\n\ndef releaseCreate : Nat := %d\n\n", releaseBase, amount("vars.CreateBySelfdestructGas")) +
		fmt.Sprintf("def expBase : Nat := %d\n\ndef expByte : Nat := %d\n\n", amount("vars.ExpGas"), amount("vars.ExpByteEIP158")) +
		fmt.Sprintf("def warmPrice : Nat := %d\n\ndef coldPrice : Nat := %d\n\n", amount("vars.WarmStorageReadCostEIP2929"), amount("vars.ColdAccountAccessCostEIP2929")) +
		"def memoryOp : Mem → VMMemory.Op\n" + strings.Join(mem, "\n") + "\n\nend Ghost.VMFlow\n"
	require(os.WriteFile(filepath.Join(os.Args[2], "FlowTable.lean"), []byte(output), 0600) == nil, "flow table")
}

func main() {
	callProjection()
	control()
	values()
	scalarHandlers()
	environment()
	data()
	dynamicWords()
	accountReads()
	releaseRules()
	receiptsAndReturnData()
	emitFlow()
	receiptPath()
}
