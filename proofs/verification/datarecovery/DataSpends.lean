import DataOpenings

namespace Ghost.DataRecovery
open Ghost.Recovery

structure Addressed where
  succeeded : Bool
  topics : Topics
  size : Nat
  first : Nat

def decodeLog (x : Addressed) := dataLog x.succeeded x.topics x.size x.first

theorem eventMembership {events : List Event} :
    (m,p) ∈ entries events ↔ Event.spend m p ∈ events := by
  induction events with
  | nil => simp [entries]
  | cons event rest ih => cases event <;> simp [entries,ih]

theorem logMembership {fs : List Frame} :
    (m,p) ∈ logs (fs.map block) ↔ ∃ f ∈ fs, Event.spend m p ∈ f.events := by
  rw [logs,List.mem_flatMap]
  constructor
  · rintro ⟨b,inBlocks,spent⟩
    obtain ⟨f,h,rfl⟩ := List.mem_map.mp inBlocks
    exact ⟨f,h,eventMembership.mp spent⟩
  rintro ⟨f,h,spent⟩
  exact ⟨block f,List.mem_map_of_mem h,eventMembership.mpr spent⟩

variable {network : Nat} {q : Plan} {s : State} {pred : Predecessor} {fs : List Frame} {xs : Spends}

theorem readPosition {i : Nat} (aligned : Aligned s.index xs)
    (ok : (refresh pred network q s fs).error = none)
    (found : row ∈ (refresh pred network q s fs).rows) :
    readAt tip row.stored = some (.spent (i+1),some p) ↔
    tip = (view q).tip ∧ (xs ++ logs (fs.map block))[i]? = some (row.item.marker,p) := by
  have rows := (successRetainsSelection aligned ok).2
  rw [((recordSuccess _ _ _).mp rows).2] at found
  obtain ⟨item,_,rfl⟩ := List.mem_map.mp found
  rw [reportAt]
  by_cases same : tip = (view q).tip
  · simp only [same,if_true,Option.some.injEq,true_and]
    exact spentAt (allSpends aligned ok)
  simp [same]

theorem spendEventIff (aligned : Aligned s.index xs)
    (ok : (refresh pred network q s fs).error = none)
    (found : row ∈ (refresh pred network q s fs).rows) :
    (∃ i, readAt (view q).tip row.stored = some (.spent (i+1),some p)) ↔
    (row.item.marker,p) ∈ xs ∨ ∃ f ∈ fs, Event.spend row.item.marker p ∈ f.events := by
  simp only [readPosition aligned ok found, true_and, ←List.mem_iff_getElem?, List.mem_append, logMembership]

-- Addressed records come from the selected account after native decoding
-- and receipt-root verification. No redeclaration of a consensus rule.
theorem decodedSpendIff {g a b : Nat} (wire : Frame → List Addressed)
    (decoded : ∀ f ∈ fs, f.events = (wire f).map decodeLog)
    (ok : (refresh pred network q (genesis g a b) fs).error = none)
    (found : row ∈ (refresh pred network q (genesis g a b) fs).rows) :
    (∃ i, readAt (view q).tip row.stored = some (.spent (i+1),some p)) ↔
    ∃ f ∈ fs, ∃ l ∈ wire f, l.succeeded = true ∧ l.topics = .reveal row.item.marker ∧
      l.size = 21 ∧ l.first = p ∧ (p = 1 ∨ p = 2) := by
  rw [spendEventIff initialAligned ok found]
  simp only [List.not_mem_nil,false_or]
  constructor
  · rintro ⟨f,h,member⟩
    rw [decoded f h] at member
    obtain ⟨l,mem,eq⟩ := List.mem_map.mp member
    exact ⟨f,h,l,mem,spendIff.mp eq⟩
  rintro ⟨f,h,l,mem,condition⟩
  refine ⟨f,h,?_⟩
  rw [decoded f h]
  exact List.mem_map.mpr ⟨l,mem,spendIff.mpr condition⟩

theorem unspentExactly (aligned : Aligned s.index xs)
    (ok : (refresh pred network q s fs).error = none)
    (found : row ∈ (refresh pred network q s fs).rows) :
    readAt (view q).tip row.stored = some (.unspent,none) ↔
    row.item.marker ∉ xs.map Prod.fst ∧
    ∀ f ∈ fs, ∀ p, Event.spend row.item.marker p ∉ f.events := by
  obtain ⟨healthy,eq⟩ := (recordSuccess _ _ _).mp (successRetainsSelection aligned ok).2
  rw [eq] at found
  obtain ⟨item,mem,rfl⟩ := List.mem_map.mp found
  have nz : item.marker ≠ 0 := fun zero => healthy (List.mem_map.mpr ⟨item,mem,zero⟩)
  rw [reportAt,if_pos rfl,Option.some.injEq,absentIff (allSpends aligned ok) nz,List.map_append,
      List.mem_append,not_or]
  apply and_congr_right
  intro _
  constructor
  · intro absent f seen p spent
    exact absent (List.mem_map.mpr ⟨(item.marker,p),logMembership.mpr ⟨f,seen,spent⟩,rfl⟩)
  intro none member
  obtain ⟨⟨m,p⟩,inLog,eq⟩ := List.mem_map.mp member
  obtain ⟨f,seen,spent⟩ := logMembership.mp inLog
  change m = item.marker at eq
  subst m
  exact none f seen p spent

theorem logLimit (aligned : Aligned s.index xs) (small : xs.length ≤ capacity)
    (writes : Writes pred s.index ys t) : (xs ++ ys).length ≤ capacity := by
  cases writes with
  | start => simpa
  | step earlier ok =>
    have size := (writtenIndex aligned earlier).width
    have bound := (insertIff.mp ok).2.2
    rw [size] at bound
    rw [←List.append_assoc,List.length_append]
    exact bound

theorem boundedSlot {g a b : Nat} {i : Nat}
    (ok : (refresh pred network q (genesis g a b) fs).error = none)
    (found : row ∈ (refresh pred network q (genesis g a b) fs).rows)
    (checked : readAt tip row.stored = some (.spent (i+1),some code)) :
    let index := (runTrial pred q (genesis g a b) fs).last.state.index
    i+1 < 2^40 ∧ purposeSlot (i+1) < index.purposes.length ∧
      index.purposes[purposeSlot (i+1)]? = some code := by
  have h := (fromGenesis ok).1
  have limit : (logs (fs.map block)).length ≤ capacity :=
    logLimit (s := genesis g a b) initialAligned (by simp) (coversBoth ok).2.2.2.2.1
  have atIndex : (logs (fs.map block))[i]? = some (row.item.marker,code) :=
    ((readPosition initialAligned ok found).mp checked).2
  have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold capacity at limit
    omega
  · rw [h.codes,List.length_map]
    exact bound
  rw [h.codes,purposeSlot,Nat.add_sub_cancel,List.getElem?_map,atIndex]; rfl

#print axioms eventMembership
#print axioms logMembership
#print axioms readPosition
#print axioms spendEventIff
#print axioms decodedSpendIff
#print axioms unspentExactly
#print axioms logLimit
#print axioms boundedSlot

end Ghost.DataRecovery
