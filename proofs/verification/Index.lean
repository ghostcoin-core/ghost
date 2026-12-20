import Interval

/- A marker is recorded twice. The direct slot is used for spending.
   The indexed tree is used for authenticated membership and absence.
   Work with positive 256-bit keys and project the two changed records.
   The zero sentinel has no spend slot. -/
namespace Ghost.Opening

def positive (x : Nat) := 0 < x ∧ x < 2^256
def markerSlot (a : Spend.Address) (x : Nat) : Spend.Slot := (a, BitVec.ofNat 256 x)
def vacant (s : Spend.Store) (a : Spend.Address) (x : Nat) := s (markerSlot a x) = 0

def Owner (ix : Index) (x i : Nat) := ∃ c, ix i = some c ∧ Gap c.key x c.next
def Unambiguous (ix : Index) := ∀ x i j, Owner ix x i → Owner ix x j → i = j
def Stored (ix : Index) (x v : Nat) :=
  ∃ i c, ix i = some c ∧ c.key = x ∧ c.extra = v

structure Exact (a : Spend.Address) (s : Spend.Store) (ix : Index) : Prop where
  unique : Unambiguous ix
  absent : ∀ x, positive x → ((∃ i, Owner ix x i) ↔ vacant s a x)
  present : ∀ x, positive x → ((∃ v, Stored ix x v) ↔ ¬ vacant s a x)

def sentinel (extra : Nat) : Index :=
  fun i => if i = 0 then some ⟨0, 0, 0, extra⟩ else none

theorem initial (extra : Nat) (a : Spend.Address) : Exact a (fun _ => 0) (sentinel extra) := by
  have at0 {i : Nat} {c : Cell} (h : sentinel extra i = some c) :
      i = 0 ∧ c.key = 0 := by
    unfold sentinel at h
    split at h
    next z => cases h; exact ⟨z,rfl⟩
    · contradiction
  constructor
  · rintro x i j ⟨c,h,_⟩ ⟨d,k,_⟩
    exact (at0 h).1.trans (at0 k).1.symm
  · intro x pos
    exact ⟨fun _ => rfl, fun _ => ⟨0, ⟨0,0,0,extra⟩, rfl, pos.1, Or.inr rfl⟩⟩
  · intro x pos
    constructor
    · rintro ⟨v,i,c,h,k,_⟩
      exact False.elim (Nat.ne_of_gt pos.1 (k.symm.trans (at0 h).2))
    · exact fun h => False.elim (h rfl)

-- The low entry keeps its position. Its former interval splits at the
-- new key. Only the upper part moves to the new entry.
def relocate (low dest key x i : Nat) :=
  if i = low ∧ key < x then dest else i

structure Insertion (ix : Index) (low dest key : Nat) (old : Cell) : Prop where
  before : ix low = some old
  fresh : ix dest = none
  inside : Gap old.key key old.next
  range : positive key

variable {ix : Index} {lo dst k : Nat} {old : Cell}

theorem different (h : Insertion ix lo dst k old) : lo ≠ dst := by
  intro eq
  have wrong := h.before
  rw [eq, h.fresh] at wrong
  contradiction

theorem gapsAfter (unique : Unambiguous ix) (h : Insertion ix lo dst k old) (v x j : Nat) :
    Owner (insertCell ix lo dst k v old) x j ↔
      x ≠ k ∧ ∃ i, Owner ix x i ∧ j = relocate lo dst k x i := by
  have sep := different h
  have inside := h.inside
  have pos := h.range.1
  unfold Gap at inside
  constructor
  · rintro ⟨c,found,gap⟩
    unfold insertCell at found
    split at found
    next add =>
      cases found
      change Gap k x old.next at gap
      exact ⟨(Nat.ne_of_lt gap.1).symm, lo, ⟨old, h.before,
        Nat.lt_trans inside.1 gap.1, gap.2⟩, by simp [relocate, gap.1, add]⟩
    next notAdd =>
      split at found
      next lower =>
        cases found
        change Gap old.key x k at gap
        unfold Gap at gap
        exact ⟨by omega, lo, ⟨old,h.before,gap.1,by omega⟩, by simp [relocate, lower, show ¬k < x by omega]⟩
      next other =>
        have prior : Owner ix x j := ⟨c,found,gap⟩
        have ne : x ≠ k := by
          intro same
          subst x
          exact other (unique _ _ _ prior ⟨old,h.before,h.inside⟩)
        exact ⟨ne,j,prior,by simp [relocate,other]⟩
  · rintro ⟨ne,i,⟨c,found,gap⟩,rfl⟩
    have notDest : i ≠ dst := by
      intro a
      rw [a,h.fresh] at found
      contradiction
    by_cases lower : i = lo
    · subst i
      rw [h.before] at found
      cases found
      by_cases upper : k < x
      · simp only [relocate, and_self, upper, if_true]
        exact ⟨⟨k,old.next,old.nextIndex,v⟩,by simp [insertCell],upper,gap.2⟩
      · rw [show relocate lo dst k x lo = lo by simp [relocate,upper]]
        exact ⟨{old with next := k, nextIndex := dst},by simp [insertCell,sep],gap.1,Or.inl (show x < k by omega)⟩
    · exact ⟨c,by simp [relocate,lower,insertCell,notDest,found],gap⟩

theorem recordsAfter (h : Insertion ix lo dst k old) (v x extra : Nat) :
    Stored (insertCell ix lo dst k v old) x extra ↔
      (k = x ∧ v = extra) ∨ Stored ix x extra := by
  constructor
  · rintro ⟨i,c,found,key,value⟩
    unfold insertCell at found
    split at found
    · cases found; exact Or.inl ⟨key,value⟩
    · split at found
      · cases found; exact Or.inr ⟨lo,old,h.before,key,value⟩
      · exact Or.inr ⟨i,c,found,key,value⟩
  · rintro (⟨rfl,rfl⟩ | ⟨i,c,found,key,value⟩)
    · exact ⟨dst,⟨k,old.next,old.nextIndex,v⟩,by simp [insertCell],rfl,rfl⟩
    · have notDest : i ≠ dst := by
        intro a
        rw [a,h.fresh] at found
        contradiction
      by_cases lower : i = lo
      · subst i
        rw [h.before] at found
        cases found
        exact ⟨lo,{old with next := k, nextIndex := dst},by simp [insertCell,notDest],key,value⟩
      · exact ⟨i,c,by simp [insertCell,lower,notDest,found],key,value⟩

theorem vacantAfter {a s next} (marked : Spend.markSpent s (markerSlot a k) = some next)
    (key : positive k) {x} (value : positive x) :
    vacant next a x ↔ x ≠ k ∧ vacant s a x := by
  have eq : markerSlot a x = markerSlot a k ↔ x = k := by
    constructor
    · intro same
      have sameWord := congrArg (fun p : Spend.Slot => p.2.toNat) same
      simpa only [markerSlot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt key.2, Nat.mod_eq_of_lt value.2] using sameWord
    · rintro rfl; rfl
  unfold Spend.markSpent at marked
  split at marked
  · contradiction
  split at marked
  · contradiction
  cases marked
  unfold vacant
  simp only [eq]
  split
  next same => simp [same]
  next ne => simp [ne]

theorem exactInsert {a s next v}
    (before : Exact a s ix) (h : Insertion ix lo dst k old)
    (marked : Spend.markSpent s (markerSlot a k) = some next) :
    Exact a next (insertCell ix lo dst k v old) := by
  constructor
  · intro x i j left right
    obtain ⟨_,p,hp,pi⟩ := (gapsAfter before.unique h v x i).mp left
    obtain ⟨_,q,hq,qj⟩ := (gapsAfter before.unique h v x j).mp right
    rw [pi,qj,before.unique x p q hp hq]
  · intro x vx
    rw [vacantAfter marked h.range vx, ←before.absent x vx]
    constructor
    · rintro ⟨j,owns⟩
      obtain ⟨ne,i,prior,_⟩ := (gapsAfter before.unique h v x j).mp owns
      exact ⟨ne,i,prior⟩
    · rintro ⟨ne,i,prior⟩
      exact ⟨_,(gapsAfter before.unique h v x _).mpr ⟨ne,i,prior,rfl⟩⟩
  · intro x vx
    rw [vacantAfter marked h.range vx]
    constructor
    · rintro ⟨val,stored⟩ ⟨ne,empty⟩
      rcases (recordsAfter h v x val).mp stored with same | prior
      · exact ne same.1.symm
      · exact ((before.present x vx).mp ⟨val,prior⟩) empty
    · intro used
      by_cases same : x = k
      · exact ⟨v,(recordsAfter h v x v).mpr (.inl ⟨same.symm,rfl⟩)⟩
      · obtain ⟨val,prior⟩ := (before.present x vx).mpr (fun empty => used ⟨same,empty⟩)
        exact ⟨val,(recordsAfter h v x val).mpr (.inr prior)⟩

-- Only the truth of the occupied flag must be preserved across the
-- remaining storage writes. A proof of physical key separation and of
-- the storage implementation is outside this transition model.
def Preserved (a : Spend.Address) (before after : Spend.Store) : Prop :=
  ∀ x, positive x → (vacant before a x ↔ vacant after a x)

theorem transferExact {a s next} (ok : Exact a s ix) (keep : Preserved a s next) :
    Exact a next ix :=
  ⟨ok.unique, fun x h => (ok.absent x h).trans (keep x h),
    fun x h => (ok.present x h).trans (not_congr (keep x h))⟩

inductive Indexed (a : Spend.Address) : Spend.Store → Index → Prop
  | start (extra : Nat) : Indexed a (fun _ => 0) (sentinel extra)
  | write {s ix lo dst k old wrote next v}
      (prior : Indexed a s ix)
      (plan : Insertion ix lo dst k old)
      (slot : Spend.markSpent s (markerSlot a k) = some wrote)
      (kept : Preserved a wrote next) :
      Indexed a next (insertCell ix lo dst k v old)
  | unchanged {s ix next} (prior : Indexed a s ix)
      (kept : Preserved a s next) : Indexed a next ix

theorem indexAgreement {a s ix} (h : Indexed a s ix) : Exact a s ix := by
  induction h with
  | start extra => exact initial extra a
  | write _ plan slot kept ih => exact transferExact (exactInsert ih plan slot) kept
  | unchanged _ kept ih => exact transferExact ih kept

theorem absenceExcludesSpend {a s ix x i}
    (h : Indexed a s ix) (key : positive x) (gap : Owner ix x i) :
    vacant s a x ∧ ¬ ∃ extra, Stored ix x extra := by
  have ok := indexAgreement h
  have empty := (ok.absent x key).mp ⟨i,gap⟩
  exact ⟨empty,fun h' => ((ok.present x key).mp h') empty⟩

end Ghost.Opening
#print axioms Ghost.Opening.initial
#print axioms Ghost.Opening.gapsAfter
#print axioms Ghost.Opening.recordsAfter
#print axioms Ghost.Opening.vacantAfter
#print axioms Ghost.Opening.exactInsert
#print axioms Ghost.Opening.indexAgreement
#print axioms Ghost.Opening.absenceExcludesSpend
