// Extend the ordinary call projection to repeated visits and slot rollback.
package main

func main() {
	revisionProjection()
	clear(functions)
	clear(declarations)
	load("core/state/access_list.go")
	load("core/state/transient_storage.go")
	load("core/state/state_object.go")
	exact("accessList.Contains", "idx,ok:=al.addresses[address]if!ok{returnfalse,false}ifidx==-1{returntrue,false}"+
		"_,slotPresent=al.slots[idx][slot]returntrue,slotPresent")
	exact("accessList.AddSlot", "idx,addrPresent:=al.addresses[address]if!addrPresent||idx==-1{"+
		"al.addresses[address]=len(al.slots)slotmap:=map[common.Hash]struct{}{slot:{}}"+
		"al.slots=append(al.slots,slotmap)return!addrPresent,true}slotmap:=al.slots[idx]"+
		"if_,ok:=slotmap[slot];!ok{slotmap[slot]=struct{}{}returnfalse,true}returnfalse,false")
	exact("accessList.DeleteSlot", "idx,addrOk:=al.addresses[address]"+
		"if!addrOk{panic(\"revertingslotchange,addressnotpresentinlist\")}"+
		"slotmap:=al.slots[idx]delete(slotmap,slot)iflen(slotmap)==0{al.slots=al.slots[:idx]al.addresses[address]=-1}")
	exact("accessList.DeleteAddress", "delete(al.addresses,address)")
	exact("transientStorage.Set", "if_,ok:=t[addr];!ok{t[addr]=make(Storage)}t[addr][key]=value")
	exact("transientStorage.Get", "val,ok:=t[addr]if!ok{returncommon.Hash{}}returnval[key]")
	body("stateObject.GetCommittedState",
		"{ifvalue,pending:=s.pendingStorage[key];pending{returnvalue}ifvalue,cached:=s.originStorage[key];cached{returnvalue}",
		"ifs.db.snap==nil||err!=nil{", "val,err:=tr.GetStorage(s.address,key.Bytes())", "value.SetBytes(val)",
		"s.originStorage[key]=valuereturnvalue}")
}
