import WireHistory

namespace Ghost.CoinVisitor
open HeaderParse
open ReceiptRead (events coinVisit Log)

-- A total count, used only after the whole batch was accepted.
def rowsOf (o : Inputs) (raw : Bytes) :=
  (ReceiptRead.one o.account o.tags raw).getD []

theorem ordered {o b} (ok : (packet o b).receipts = true) :
    (packet o b).records = (b.raw.flatMap (rowsOf o)).map (lower o) := by
  obtain ⟨rs,decoded⟩ := Option.isSome_iff_exists.mp (show (recoveredRows o b).isSome = true from ok)
  rw [(packetOrder decoded).2]
  have parsed := (rootAndOrder.mp decoded).2
  clear decoded
  generalize b.raw = raw at parsed ⊢
  induction parsed with
  | nil => rfl
  | cons head _ ih =>
    rw [List.map_append,ih,List.flatMap_cons,List.map_append]
    simp [rowsOf,ReceiptRead.oneIff.mpr head]

theorem atIndex {α : Type} {xs : List α} {i x} (hit : xs[i]? = some x) :
    xs = xs.take i ++ x :: xs.drop (i+1) := by
  obtain ⟨found,eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [← eq,← List.drop_eq_getElem_cons found,List.take_append_drop]

theorem selectRow {α : Type} (before : List α) (x : α) (after : List α) :
    (before ++ x :: after)[before.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl

-- The physical occurrence is determined without looking for equal records.
-- Count complete prior receipts and preceding addressed logs in this one.
theorem exactOccurrence {o b j i l mode} (ok : (packet o b).receipts = true)
    (origin : Origin o b j i l) (shape : ReceiptRead.Recognized o.tags l.topics l.data.length mode) :
    ∃ raw h rows, b.raw[j]? = some raw ∧ ReceiptRead.WellFormed raw h ∧
      ReceiptRead.Prefix h.logs rows [] ∧ rows[i]? = some l ∧
      (packet o b).records[((b.raw.take j).flatMap (rowsOf o)).length +
        ((events o.account true 0 (rows.take i)).filterMap (coinVisit o.tags)).length]? =
        some (lower o (ReceiptRead.decode mode l.topics l.data)) := by
  obtain ⟨raw,h,rows,receipt,head,body,log,addr,success⟩ := origin
  refine ⟨raw,h,rows,receipt,head,body,log,?_⟩
  obtain ⟨rs,decoded⟩ := Option.isSome_iff_exists.mp (show (recoveredRows o b).isSome = true from ok)
  obtain ⟨ys,valid⟩ := eachParsed decoded (List.mem_of_getElem? receipt)
  have selected := ReceiptRead.oneIff.mpr valid
  obtain ⟨g,ls,well,logs,emitted⟩ := valid
  have outputs := (ReceiptRead.emissions.mp emitted).2
  rw [← visits well logs,visits head body,success] at outputs
  have one : rowsOf o raw = (events o.account true 0 rows).filterMap (coinVisit o.tags) := by
    simp [rowsOf,selected,outputs]
  let r := ReceiptRead.decode mode l.topics l.data
  let before := (events o.account true 0 (rows.take i)).filterMap (coinVisit o.tags)
  have split : ∃ rest, rowsOf o raw = before ++ r :: rest := by
    rw [one,atIndex log]
    have hit (n) : coinVisit o.tags ⟨n,true,l⟩ = some r :=
      ReceiptRead.coinIff.mpr ⟨mode,shape,rfl⟩
    simp [ReceiptRead.appendEvents,events,addr,List.filterMap_append,hit,before]
  obtain ⟨rest,cut⟩ := split
  rw [ordered ok,List.getElem?_map]
  conv => lhs; arg 2; arg 1; arg 2; rw [atIndex receipt]
  rw [List.flatMap_append,List.flatMap_cons,cut,List.append_assoc before,
    List.cons_append,← List.append_assoc,← List.length_append,selectRow]
  rfl

theorem checkedIndex {state : CoinRecovery.Progress} {height rows i row}
    (valid : CoinRecovery.recordsCheck height state rows = none)
    (entry : rows[i]? = some row) :
    ∃ before, CoinRecovery.recordCheck before height row = none ∧ before.count = state.count + i := by
  induction rows generalizing state i with
  | nil => simp at entry
  | cons r rows ih =>
    obtain ⟨head,tail⟩ := (CoinRecovery.recordsCons ..).mp valid
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at entry
      exact ⟨state,entry ▸ head,rfl⟩
    | succ i =>
      obtain ⟨prev,checked,count⟩ := ih tail (by simpa only [List.getElem?_cons] using entry)
      refine ⟨prev,checked,?_⟩
      simp only [CoinRecovery.advance] at count
      omega

def contribution (o : Inputs) (b : InputBlock) := (b.raw.flatMap (rowsOf o)).length

theorem blockStart {o before b after state}
    (ok : CoinRecovery.evidence state (packets o (before ++ b :: after))) :
    ∃ start, CoinRecovery.verified start (packet o b) ∧
      start.count = state.count + (before.map (contribution o)).sum := by
  induction before generalizing state with
  | nil => exact ⟨_,ok.1,rfl⟩
  | cons head before ih =>
    obtain ⟨atBlock,checked,count⟩ := ih ok.2
    refine ⟨atBlock,checked,?_⟩
    have decoded := ordered (o := o) (b := head) ok.1.2.2.1
    rw [(CoinRecovery.publication state (packet o head)).2,decoded,List.length_map] at count
    rw [count,List.map_cons,List.sum_cons,Nat.add_assoc]
    rfl

-- The numerical global position read from an individual log counts
-- prior accepted appends, even across receipt and block boundaries.
theorem wirePosition {o s c before b after j i l mode}
    (bounded : c.tip.height ≤ CoinRecovery.maxHeight)
    (read : (restore o s c (before ++ b :: after)).2.success = true)
    (origin : Origin o b j i l)
    (shape : ReceiptRead.Recognized o.tags l.topics l.data.length mode) :
    location l.data < CoinRecovery.noPosition ∧
    ∃ raw h rows, b.raw[j]? = some raw ∧ ReceiptRead.WellFormed raw h ∧
      ReceiptRead.Prefix h.logs rows [] ∧ rows[i]? = some l ∧
      location l.data = s.saved.snapshot.progress.count + (before.map (contribution o)).sum +
        ((b.raw.take j).flatMap (rowsOf o)).length +
        ((events o.account true 0 (rows.take i)).filterMap (coinVisit o.tags)).length := by
  obtain ⟨state,verified,offset⟩ := blockStart (checkedBatch bounded read)
  obtain ⟨raw,h,rows,wire,head,logs,idx,atRow⟩ := exactOccurrence verified.2.2.1 origin shape
  obtain ⟨prev,checked,count⟩ := checkedIndex verified.2.2.2.1 atRow
  obtain ⟨loc,fits,_⟩ := CoinRecovery.exactPosition checked
  have actual := (globalIndex o (ReceiptRead.decode mode l.topics l.data)).1.trans
    (header mode l.topics l.data).2.2.2
  rw [← actual,loc,count,offset]
  exact ⟨by rwa [loc,count,offset] at fits,raw,h,rows,wire,head,logs,idx,Nat.add_assoc .. |>.symm⟩

theorem validSpend {o s c bs b m p} (bounded : c.tip.height ≤ CoinRecovery.maxHeight)
    (read : (restore o s c bs).2.success = true) (member : b ∈ bs) (spent : SpendAt o b m p) :
    m ≠ 0 ∧ p < CoinRecovery.noPosition := by
  obtain ⟨state,verified⟩ := checkedAll (checkedBatch bounded read) (List.mem_map_of_mem member)
  have entry := (entryIff (o := o) (b := b) verified.2.2.1 m p).mpr spent
  obtain ⟨r,mem,added⟩ := List.mem_flatMap.mp entry
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,checked,_⟩ := checkedIndex verified.2.2.2.1 index
  unfold CoinRecovery.addition at added
  cases act : r.event.spent with
  | none => simp [act] at added
  | some k =>
    simp [act] at added
    rw [added.1,added.2]
    exact ⟨(((CoinRecovery.validRecord ..).mp checked).2.2 k act).1,
      (CoinRecovery.exactPosition checked).2.1⟩

theorem seenAtTip {o s c bs m} (bounded : c.tip.height ≤ CoinRecovery.maxHeight)
    (read : (restore o s c bs).2.success = true) :
    CoinRecovery.spent (ledger o bs) m = true ↔ Seen o bs m := by
  rw [seenIff (allParsed bounded read)]
  refine and_iff_right_of_imp ?_
  rintro ⟨b,member,p,spend⟩
  exact (validSpend bounded read member spend).1

#print axioms ordered
#print axioms atIndex
#print axioms selectRow
#print axioms exactOccurrence
#print axioms checkedIndex
#print axioms blockStart
#print axioms wirePosition
#print axioms validSpend
#print axioms seenAtTip

end Ghost.CoinVisitor
