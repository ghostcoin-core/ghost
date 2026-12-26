// Extend the sibling VM projection with the ordinary processor loop,
// account touches, dirty selection and finalization boundaries.
package main

func main() {
	siblingProjection()
	clear(functions)
	clear(declarations)
	load("core/state_processor.go")
	body("StateProcessor.Process", "usedGas=new(uint64)", "gp=new(GasPool).AddGas(block.GasLimit())",
		"vmenv=vm.NewEVM(context,vm.TxContext{},statedb,p.config,cfg)",
		"fori,tx:=rangeblock.Transactions(){", "msg,err:=TransactionToMessage(tx,signer,header.BaseFee)",
		"statedb.SetTxContext(tx.Hash(),i)"+
			"receipt,err:=applyTransaction(msg,p.config,gp,statedb,blockNumber,blockHash,tx,usedGas,vmenv)",
		"iferr!=nil{returnnil,nil,0,", "receipts=append(receipts,receipt)allLogs=append(allLogs,receipt.Logs...)}",
		"returnreceipts,allLogs,*usedGas,nil}")
	body("applyTransaction", "txContext:=NewEVMTxContext(msg)evm.Reset(txContext,statedb)",
		"result,err:=ApplyMessage(evm,msg,gp)",
		"eip161d:=config.IsEnabled(config.GetEIP161dTransition,blockNumber)"+
			"ifconfig.IsEnabled(config.GetEIP658Transition,blockNumber){statedb.Finalise(eip161d)}"+
			"else{root=statedb.IntermediateRoot(eip161d).Bytes()}*usedGas+=result.UsedGas")
	clear(functions)
	clear(declarations)
	load("core/vm/evm.go")
	exact("EVM.Reset", "evm.TxContext=txCtxevm.StateDB=statedbevm.unverifiable=nil")
	clear(functions)
	clear(declarations)
	load("core/state/statedb.go")
	load("core/state/state_object.go")
	load("core/state/journal.go")
	exact("StateDB.SetTxContext", "s.thash=thashs.txIndex=ti")
	exact("StateDB.TxIndex", "returns.txIndex")
	exact("stateObject.AddBalance", "ifamount.IsZero(){ifs.empty(){s.touch()}return}"+
		"s.SetBalance(new(uint256.Int).Add(s.Balance(),amount))")
	exact("stateObject.SubBalance", "ifamount.IsZero(){return}s.SetBalance(new(uint256.Int).Sub(s.Balance(),amount))")
	exact("journal.append", "j.entries=append(j.entries,entry)ifaddr:=entry.dirtied();addr!=nil{j.dirties[*addr]++}")
	exact("journal.revert", "fori:=len(j.entries)-1;i>=snapshot;i--{j.entries[i].revert(statedb)"+
		"ifaddr:=j.entries[i].dirtied();addr!=nil{ifj.dirties[*addr]--;j.dirties[*addr]==0{delete(j.dirties,*addr)}}}"+
		"j.entries=j.entries[:snapshot]")
	exact("storageChange.dirtied", "returnch.account")
	exact("transientStorageChange.dirtied", "returnnil")
	body("StateDB.Finalise", "foraddr:=ranges.journal.dirties{obj,exist:=s.stateObjects[addr]if!exist{continue}",
		"ifobj.selfDestructed||(deleteEmptyObjects&&obj.empty()){",
		"}else{obj.finalise(true)}obj.created=falses.stateObjectsPending[addr]=struct{}{}"+
			"s.stateObjectsDirty[addr]=struct{}{}", "s.clearJournalAndRefund()}")
	exact("StateDB.clearJournalAndRefund", "iflen(s.journal.entries)>0{s.journal=newJournal()s.refund=0}"+
		"s.validRevisions=s.validRevisions[:0]")
	body("StateDB.IntermediateRoot", "s.Finalise(deleteEmptyObjects)", "foraddr:=ranges.stateObjectsPending{",
		"obj.updateRoot()", "iflen(s.stateObjectsPending)>0{s.stateObjectsPending=make(map[common.Address]struct{})}",
		"returns.trie.Hash()}")
}
