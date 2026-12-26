import DataIndex

namespace Ghost.DataRecovery
open Ghost.Recovery

abbrev Outcome := Status × Option Nat

-- status rejects the sentinel before consulting the index. records
-- returns no partial vector on a rejected marker.
def outcome (s : Index) (marker : Nat) : Outcome :=
  match s.positions marker with
  | some atPos => (.spent atPos, s.purposes[purposeSlot atPos]?)
  | none => (.unspent, none)

variable {s t : Index} {xs ys : Spends} {m i code : Nat}

theorem indexIff (h : Aligned s xs) :
    s.positions m = some (i+1) ↔ ∃ p, xs[i]? = some (m,p) := by
  rw [h.index, List.getElem?_map]
  cases e : xs[i]? with
  | none => simp
  | some pair => obtain ⟨k,p⟩ := pair; simp

theorem spentAt (h : Aligned s xs) :
    outcome s m = (.spent (i+1),some code) ↔ xs[i]? = some (m,code) := by
  constructor
  · intro eq
    cases pos : s.positions m with
    | none => simp [outcome,pos] at eq
    | some p =>
      simp only [outcome,pos,Prod.mk.injEq,Status.spent.injEq] at eq
      obtain ⟨rfl',found⟩ := eq
      subst p
      obtain ⟨v,entry⟩ := (indexIff h).mp pos
      simp [h.codes,purposeSlot,List.getElem?_map,entry] at found
      rwa [← found]
  intro entry
  have pos := (indexIff h).mpr ⟨code,entry⟩
  simp [outcome,pos,h.codes,purposeSlot,List.getElem?_map,entry]

theorem outcomeCases (h : Aligned s xs) (nz : m ≠ 0) :
    outcome s m = (.unspent,none) ∨
      ∃ i p, outcome s m = (.spent (i+1),some p) ∧ xs[i]? = some (m,p) := by
  cases pos : s.positions m with
  | none => exact .inl (by rw [outcome,pos])
  | some p =>
    cases p with
    | zero => exact False.elim (nz ((h.sentinel m).mp pos))
    | succ j =>
      obtain ⟨v,entry⟩ := (indexIff h).mp pos
      exact .inr ⟨j,v,(spentAt h).mpr entry,entry⟩

theorem absentIff (h : Aligned s xs) (nz : m ≠ 0) :
    outcome s m = (.unspent,none) ↔ m ∉ xs.map Prod.fst := by
  constructor
  · intro result member
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp member
    simp [outcome,(h.index m j).mpr hit] at result
  intro absent
  rcases outcomeCases h nz with eq | ⟨_,_,_,hit⟩
  · exact eq
  · exact False.elim (absent (List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? hit)))

theorem derivesLocation (h : Aligned s xs) (nz : m ≠ 0) :
    located xs m (outcome s m).1 ∧
    (outcome s m).2 = purpose (outcome s m).1 (some (xs.map Prod.snd)) := by
  rcases outcomeCases h nz with absent | ⟨j,p,eq,hit⟩
  · rw [absent]; exact ⟨(absentIff h nz).mp absent,rfl⟩
  rw [eq]
  exact ⟨⟨j,p,rfl,hit⟩,by simp [purpose,List.getElem?_map,hit]⟩

def sameRows (xs ys : Spends) (marker : Nat) : Prop :=
  ∀ j p : Nat, xs[j]? = some (marker,p) ↔ ys[j]? = some (marker,p)

theorem exactlyAffected (a : Aligned s xs) (b : Aligned t ys) (nz : m ≠ 0) :
    outcome s m = outcome t m ↔ sameRows xs ys m := by
  constructor
  · intro eq j p
    rw [← spentAt a, ← spentAt b, eq]
  intro same
  rcases outcomeCases a nz with miss | ⟨j,p,eq,hit⟩
  · rcases outcomeCases b nz with miss' | ⟨j,p,_,hit⟩
    · exact miss.trans miss'.symm
    rw [(spentAt a).mpr ((same j p).mpr hit)] at miss
    simp at miss
  exact eq.trans ((spentAt b).mpr ((same j p).mp hit)).symm

theorem sameAfterPrefix (base left right : Spends) (m : Nat) :
    sameRows (base ++ left) (base ++ right) m ↔ sameRows left right m := by
  constructor
  · intro eq j p
    have h := eq (base.length+j) p
    simpa only [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left] using h
  intro eq j p
  by_cases early : j < base.length
  · rw [List.getElem?_append_left early,List.getElem?_append_left early]
  rw [List.getElem?_append_right (Nat.le_of_not_lt early),
    List.getElem?_append_right (Nat.le_of_not_lt early)]
  apply eq

-- Replacement can also move a spend without changing its purpose.
theorem unchangedOnReplacement {base : Index} {log : Spends}
    (h : Aligned base log) (left : Writes pred base xs s) (right : Writes pred base ys t) (nz : m ≠ 0) :
    outcome s m = outcome t m ↔ sameRows xs ys m := by
  rw [exactlyAffected (writtenIndex h left) (writtenIndex h right) nz, sameAfterPrefix]

theorem changesPurpose {j : Nat} (a : Aligned s xs) (b : Aligned t ys)
    (old : xs[i]? = some (m,revealCode)) (fresh : ys[j]? = some (m,revokeCode)) :
    (outcome s m).2 = some 1 ∧ (outcome t m).2 = some 2 := by
  rw [(spentAt a).mpr old, (spentAt b).mpr fresh]
  exact ⟨rfl,rfl⟩

structure Opening where
  commitment : Nat
  length : Nat
  position : Nat
  marker : Nat
  deriving DecidableEq

structure Record where
  item : Opening
  chainId : Nat
  path : Nat
  root : Nat
  stored : Stored
  deriving DecidableEq

structure View where
  chainId : Nat
  root : Nat
  tip : Tip
  path : Nat → Nat

def record (v : View) (s : Index) (x : Opening) : Record :=
  let o := outcome s x.marker
  ⟨x,v.chainId,v.path x.position,v.root,⟨v.tip,o.1,o.2⟩⟩

def records (v : View) (s : Index) (items : List Opening) : Option (List Record) :=
  if 0 ∈ items.map Opening.marker then none else some (items.map (record v s))

theorem recordSuccess (v : View) (s : Index) (items : List Opening) :
    records v s items = some rows ↔
      0 ∉ items.map Opening.marker ∧ rows = items.map (record v s) := by
  by_cases bad : 0 ∈ items.map Opening.marker <;> simp [records,bad,eq_comm]

theorem everyRecord (ok : records v s items = some rows) (j : Nat) :
    rows.length = items.length ∧ rows[j]? = (items[j]?).map (record v s) := by
  rw [(recordSuccess _ _ _).mp ok |>.2]
  simp [List.getElem?_map]

theorem reportAt (v : View) (s : Index) (x : Opening) (tip : Tip) :
    readAt tip (record v s x).stored =
      if tip = v.tip then some (outcome s x.marker) else none := by
  simp [readAt,record]

theorem receiptBacked (h : Aligned s xs) (ok : records v s items = some rows)
    (mem : r ∈ rows) (read : readAt tip r.stored = some (state,some p)) :
    tip = v.tip ∧ ∃ i, state = .spent (i+1) ∧ xs[i]? = some (r.item.marker,p) := by
  obtain ⟨good,rfl⟩ := (recordSuccess _ _ _).mp ok
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have nz : x.marker ≠ 0 := fun eq => good (eq ▸ List.mem_map_of_mem (f := Opening.marker) hx)
  rw [reportAt] at read
  split at read
  · rename_i same
    rcases outcomeCases h nz with miss | ⟨i,code,eq,hit⟩
    · simp [miss] at read
    simp [eq] at read
    obtain ⟨rfl,rfl⟩ := read
    exact ⟨same,i,rfl,hit⟩
  contradiction

#print axioms indexIff
#print axioms spentAt
#print axioms outcomeCases
#print axioms absentIff
#print axioms derivesLocation
#print axioms exactlyAffected
#print axioms sameAfterPrefix
#print axioms unchangedOnReplacement
#print axioms changesPurpose
#print axioms recordSuccess
#print axioms everyRecord
#print axioms reportAt
#print axioms receiptBacked

end Ghost.DataRecovery
