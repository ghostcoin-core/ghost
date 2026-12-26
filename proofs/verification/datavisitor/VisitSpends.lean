import VisitBlock

namespace Ghost.DataVisitor
open HeaderParse DataRecovery Recovery

def spendAt (o : Inputs) (v : ReceiptRead.Visit) : Option (Nat × Nat) :=
  match callback o v with
  | .spend marker p => some (integer marker,p)
  | _ => none

def spent (o : Inputs) (bs : List InputBlock) : Spends :=
  bs.flatMap fun b => b.receipts.flatMap fun raw => (trace o raw).calls.filterMap (spendAt o)

def Present (o : Inputs) (bs : List InputBlock) (m p : Nat) :=
  ∃ b ∈ bs, ∃ raw ∈ b.receipts, Spending o raw m p

theorem entriesAppend (xs ys : List Event) : entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [entries,ih]

theorem visitsInOrder (o : Inputs) (vs : List ReceiptRead.Visit) :
    entries (emitted o vs) = vs.filterMap (spendAt o) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [show emitted o (v::vs) = toEvent o (callback o v)::emitted o vs by rfl]
    rw [List.filterMap_cons,spendAt]
    cases callback o v <;> simp [toEvent,entries,ih]

theorem packetEntries (o : Inputs) (raw : Bytes) :
    entries (packet o raw) = (trace o raw).calls.filterMap (spendAt o) := by
  simp only [packet,entriesAppend,visitsInOrder,terminal]
  split <;> simp [entries]

theorem rawEntries (o : Inputs) (raws : List Bytes) : entries (stream o raws) =
    raws.flatMap fun raw => (trace o raw).calls.filterMap (spendAt o) := by
  induction raws with
  | nil => rfl
  | cons r rs ih => simpa [stream,entriesAppend,packetEntries] using ih

theorem tipEntries (o bs) : logs ((history o bs).map block) = spent o bs := by
  simp [logs,history,spent,block,project,rawEntries,List.flatMap_map,Function.comp_def]

variable {o : Inputs} {pred : Predecessor} {q : Plan} {s : State}
  {network : Nat} {bs : List InputBlock} {prior : Spends} {m p : Nat}

theorem spendInBlock {b : InputBlock} (good : WellRead o b) :
    Event.spend m p ∈ (project o b).events ↔ ∃ raw ∈ b.receipts, Spending o raw m p := by
  change Event.spend m p ∈ stream o b.receipts ↔ _
  rw [stream,List.mem_flatMap]
  exact exists_congr fun raw => and_congr_right fun member =>
    spendOrigin (cleanStream good.2 raw member)

theorem actualSpends (ok : (restore o pred network q s bs).error = none) :
    (m,p) ∈ spent o bs ↔ Present o bs m p := by
  rw [← tipEntries,logMembership]
  constructor
  · rintro ⟨f,mem,seen⟩
    obtain ⟨b,member,rfl⟩ := List.mem_map.mp mem
    exact ⟨b,member,(spendInBlock (allGood ok b member)).mp seen⟩
  · rintro ⟨b,member,seen⟩
    exact ⟨project o b,List.mem_map_of_mem member,(spendInBlock (allGood ok b member)).mpr seen⟩

-- Receipt order determines the one-based position. Reads also require
-- the exact network and tip hash used when producing this report.
theorem atSlot {row : Record} {i : Nat} {tip : Tip} (aligned : Aligned s.index prior)
    (ok : (restore o pred network q s bs).error = none)
    (found : row ∈ (restore o pred network q s bs).rows) :
    readAt tip row.stored = some (.spent (i+1),some p) ↔
      tip = (view q).tip ∧ (prior ++ spent o bs)[i]? = some (row.item.marker,p) := by
  rw [← tipEntries]
  exact readPosition aligned ok found

theorem purposeFromWire {row : Record} (aligned : Aligned s.index prior)
    (ok : (restore o pred network q s bs).error = none)
    (found : row ∈ (restore o pred network q s bs).rows) :
    (∃ i, readAt (view q).tip row.stored = some (.spent (i+1),some p)) ↔
      (row.item.marker,p) ∈ prior ∨ Present o bs row.item.marker p := by
  simp only [atSlot aligned ok found, true_and, ←List.mem_iff_getElem?, List.mem_append, actualSpends ok]

theorem fromBytes {row : Record} {g a b}
    (ok : (restore o pred network q (genesis g a b) bs).error = none)
    (found : row ∈ (restore o pred network q (genesis g a b) bs).rows) :
    (∃ i, readAt (view q).tip row.stored = some (.spent (i+1),some p)) ↔
      Present o bs row.item.marker p := by
  simpa using purposeFromWire (p := p) initialAligned ok found

theorem unspentFromWire {row : Record} (aligned : Aligned s.index prior)
    (ok : (restore o pred network q s bs).error = none)
    (found : row ∈ (restore o pred network q s bs).rows) :
    readAt (view q).tip row.stored = some (.unspent,none) ↔
      row.item.marker ∉ prior.map Prod.fst ∧ ∀ p, ¬Present o bs row.item.marker p := by
  rw [unspentExactly aligned ok found]
  apply and_congr_right
  intro _
  constructor
  · intro no p witness
    obtain ⟨b,inside,origin⟩ := witness
    exact no _ (List.mem_map_of_mem inside) p ((spendInBlock (allGood ok b inside)).mpr origin)
  · intro no f mem p bad
    obtain ⟨b,inside,rfl⟩ := List.mem_map.mp mem
    exact no p ⟨b,inside,(spendInBlock (allGood ok b inside)).mp bad⟩

theorem replaced {r : Plan} {other : List InputBlock} {i : Nat}
    (aligned : Aligned s.index prior)
    (left : (restore o pred network q s bs).error = none)
    (right : (restore o pred network r s other).error = none)
    (old : q.height = s.boundary.height) (same : r.height = s.boundary.height)
    (hit : s.scan.items[i]? = some x) :
    ∃ u v, (restore o pred network q s bs).rows[i]? = some u ∧
      (restore o pred network r s other).rows[i]? = some v ∧ u.item = x ∧ v.item = x ∧
      u.stored.tip = (view q).tip ∧ v.stored.tip = (view r).tip ∧
      ((u.stored.status,u.stored.purpose) = (v.stored.status,v.stored.purpose) ↔
        sameRows (spent o bs) (spent o other) x.marker) := by
  rw [← tipEntries,← tipEntries]
  exact replacementAt aligned left right old same hit

#print axioms entriesAppend
#print axioms visitsInOrder
#print axioms packetEntries
#print axioms rawEntries
#print axioms tipEntries
#print axioms spendInBlock
#print axioms actualSpends
#print axioms atSlot
#print axioms purposeFromWire
#print axioms fromBytes
#print axioms unspentFromWire
#print axioms replaced

end Ghost.DataVisitor
