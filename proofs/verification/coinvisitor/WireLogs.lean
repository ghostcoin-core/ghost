import WireRecords

namespace Ghost.CoinVisitor
open HeaderParse
open ReceiptRead (Prefix WellFormed Visit events ReceiptHead Log)

-- The all-accepting callback recovers the same visits for any witnesses
-- to the original envelope and its complete list of logs.
theorem visits {raw h rows} (head : WellFormed raw h) (body : Prefix h.logs rows [])
    (a : Bytes) :
    (ReceiptRead.readReceipt a (fun _ => true) raw).calls = events a h.success 0 rows := by
  have read := (ReceiptRead.receiptIff (raw := raw) (a := a) (f := fun _ => true)
    (n := rows.length) (calls := events a h.success 0 rows)).mpr
    ⟨h,rows,head,body,rfl,rfl,fun _ _ => rfl⟩
  rw [read]

theorem visitIff {o : Inputs} {raw rs} (ok : ReceiptRead.Matches o.account o.tags raw rs)
    (r : ReceiptRead.Record) :
    r ∈ rs ↔ ∃ h rows, ∃ i : Nat, ∃ l : Log, ∃ mode, WellFormed raw h ∧ Prefix h.logs rows [] ∧
      rows[i]? = some l ∧ l.address = o.account ∧ h.success = true ∧
      ReceiptRead.Recognized o.tags l.topics l.data.length mode ∧
      ReceiptRead.decode mode l.topics l.data = r := by
  obtain ⟨h,rows,head,body,emits⟩ := ok
  rw [← (ReceiptRead.emissions.mp emits).2,List.mem_filterMap]
  constructor
  · rintro ⟨v,seen,decoded⟩
    obtain ⟨i,l,idx,account,rfl⟩ := ReceiptRead.eventIndex.mp seen
    unfold ReceiptRead.coinVisit ReceiptRead.paid at decoded
    split at decoded
    · obtain ⟨mode,pred,eq⟩ := ReceiptRead.coinIff.mp decoded
      exact ⟨h,rows,i,l,mode,head,body,idx,account,by assumption,pred,eq⟩
    · contradiction
  · rintro ⟨g,logs,i,l,mode,parsed,logsOK,index,account,success,pred,eq⟩
    rw [← visits head body,visits parsed logsOK,success]
    refine ⟨⟨i,true,l⟩,ReceiptRead.eventIndex.mpr ⟨i,l,index,account,by simp⟩,?_⟩
    exact ReceiptRead.coinIff.mpr ⟨mode,pred,eq⟩

theorem perReceipt {a k raws rs} (formed : ReceiptRead.FromBlock a k raws rs)
    (r : ReceiptRead.Record) :
    r ∈ rs ↔ ∃ raw ∈ raws, ∃ out, ReceiptRead.Matches a k raw out ∧ r ∈ out := by
  induction formed with
  | nil => simp
  | @cons raw rest xs ys first _ ih =>
    rw [List.mem_append,ih]
    constructor
    · rintro (here | ⟨next,mem,out,ok,row⟩)
      · exact ⟨raw,List.mem_cons_self,xs,first,here⟩
      · exact ⟨next,List.mem_cons_of_mem _ mem,out,ok,row⟩
    · rintro ⟨next,mem,out,ok,row⟩
      rcases List.mem_cons.mp mem with rfl | later
      · have same := Option.some.inj ((ReceiptRead.oneIff.mpr first).symm.trans
          (ReceiptRead.oneIff.mpr ok))
        exact .inl (same.symm ▸ row)
      · exact .inr ⟨next,later,out,ok,row⟩

theorem eachParsed {o b rs} (ok : recoveredRows o b = some rs) {raw}
    (mem : raw ∈ b.raw) : ∃ out, ReceiptRead.Matches o.account o.tags raw out := by
  have formed := (rootAndOrder.mp ok).2
  clear ok
  generalize b.raw = raws at mem formed
  induction formed with
  | nil => contradiction
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,first⟩
    · exact ih later

theorem rowOrigin {o b rs} (ok : recoveredRows o b = some rs) (r : ReceiptRead.Record) :
    r ∈ rs ↔ Emitted o b r := by
  rw [perReceipt (rootAndOrder.mp ok).2]
  constructor
  · rintro ⟨raw,mem,out,matchOK,entry⟩
    obtain ⟨j,atReceipt⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨h,rows,i,l,mode,head,body,idx,account,paid,pred,eq⟩ := (visitIff matchOK r).mp entry
    exact ⟨j,i,l,mode,⟨raw,h,rows,atReceipt,head,body,idx,account,paid⟩,pred,eq⟩
  · rintro ⟨j,i,l,mode,⟨raw,h,rows,atReceipt,head,body,idx,account,paid⟩,pred,eq⟩
    have mem := List.mem_of_getElem? atReceipt
    obtain ⟨out,matchOK⟩ := eachParsed ok mem
    exact ⟨raw,mem,out,matchOK,(visitIff matchOK r).mpr
      ⟨h,rows,i,l,mode,head,body,idx,account,paid,pred,eq⟩⟩

theorem loweredIff {o b} (ok : (packet o b).receipts = true) (row : CoinRecovery.Record) :
    row ∈ (packet o b).records ↔ ∃ r, Emitted o b r ∧ lower o r = row := by
  obtain ⟨rs,decoded⟩ := Option.isSome_iff_exists.mp (show (recoveredRows o b).isSome = true from ok)
  simp only [(packetOrder decoded).2,List.mem_map,rowOrigin decoded]

theorem logWidths {wire rows tail} (parsed : Prefix wire rows tail) {l} (seen : l ∈ rows) :
    l.address.length = 20 ∧ (∀ t ∈ l.topics, t.length = 32) ∧ l.data.length < 2^32 := by
  induction parsed with
  | empty => contradiction
  | cons step _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · obtain ⟨_,_,shape⟩ := step
      exact ReceiptRead.logWidths (ReceiptRead.logIff.mpr shape)
    · exact ih later

theorem topicWidth {o b j i l} (seen : Origin o b j i l) : ∀ t ∈ l.topics, t.length = 32 := by
  obtain ⟨_,_,_,_,_,parsed,index,_⟩ := seen
  exact (logWidths parsed (List.mem_of_getElem? index)).2.1

#print axioms visits
#print axioms visitIff
#print axioms perReceipt
#print axioms eachParsed
#print axioms rowOrigin
#print axioms loweredIff
#print axioms logWidths
#print axioms topicWidth

end Ghost.CoinVisitor
