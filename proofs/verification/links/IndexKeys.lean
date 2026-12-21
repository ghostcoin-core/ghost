import Index

namespace Ghost.Links
open Opening

def Entry (ix : Index) (i key : Nat) :=
  ∃ c, ix i = some c ∧ c.key = key

/-- Index zero is the sentinel. Links either advance strictly or
    return to that sentinel, with both successor fields agreeing. -/
structure Chain (ix : Index) : Prop where
  base : Entry ix 0 0
  unique : ∀ i j k, Entry ix i k → Entry ix j k → i = j
  linked : ∀ i c, ix i = some c →
    c.key < 2^256 ∧ (c.key < c.next ∨ c.next = 0) ∧ Entry ix c.nextIndex c.next

variable {ix : Index} {i j x y lo dst k v : Nat} {old : Cell}

theorem oneKey (left : Entry ix i x) (right : Entry ix i y) : x = y := by
  obtain ⟨c,e,rfl⟩ := left
  obtain ⟨d,f,rfl⟩ := right
  rw [e] at f
  cases f
  rfl

theorem zeroOnly (chain : Chain ix) (found : Entry ix i x) : i = 0 ↔ x = 0 := by
  constructor
  · rintro rfl
    exact oneKey found chain.base
  · rintro rfl
    exact chain.unique i 0 0 found chain.base

theorem bounded (chain : Chain ix) (found : Entry ix i x) : x < 2^256 := by
  obtain ⟨c,e,rfl⟩ := found
  exact (chain.linked i c e).1

theorem emptyChain (extra : Nat) : Chain (sentinel extra) := by
  have one {i : Nat} {c : Cell} (h : sentinel extra i = some c) :
      i = 0 ∧ c = ⟨0,0,0,extra⟩ := by
    unfold sentinel at h
    split at h
    next eq => exact ⟨eq, (Option.some.inj h).symm⟩
    · contradiction
  constructor
  · exact ⟨_,rfl,rfl⟩
  · rintro i j x ⟨_,a,_⟩ ⟨_,b,_⟩
    exact (one a).1.trans (one b).1.symm
  · intro i c e
    rw [(one e).2]
    exact ⟨show 0 < 2^256 by decide,.inr rfl,_,rfl,rfl⟩

theorem updated (h : Insertion ix lo dst k old) :
    Entry (insertCell ix lo dst k v old) i x ↔
    (i = dst ∧ x = k) ∨ Entry ix i x := by
  constructor
  · rintro ⟨c,e,rfl⟩
    unfold insertCell at e
    split at e
    next added =>
      cases e
      exact .inl ⟨added,rfl⟩
    · split at e
      next lower =>
        cases e
        exact .inr ⟨old,lower ▸ h.before,rfl⟩
      · exact .inr ⟨_,e,rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨c,e,rfl⟩)
    · exact ⟨⟨x,old.next,old.nextIndex,v⟩,by simp [insertCell],rfl⟩
    · have away : i ≠ dst := by
        intro eq
        rw [eq,h.fresh] at e
        contradiction
      by_cases lower : i = lo
      · subst i
        rw [h.before] at e
        cases e
        exact ⟨{ old with next := k, nextIndex := dst },by simp [insertCell,away],rfl⟩
      · exact ⟨_,by simp [insertCell,away,lower,e],rfl⟩

theorem survives (h : Insertion ix lo dst k old) (found : Entry ix i x) :
    Entry (insertCell ix lo dst k v old) i x :=
  (updated h).mpr (.inr found)

theorem noSkip {a s} (acc : Exact a s ix) (key : positive x) (gap : Owner ix x j) :
    ¬Entry ix i x := by
  rintro ⟨c,e,eq⟩
  exact ((acc.present x key).mp ⟨c.extra,i,c,e,eq,rfl⟩) ((acc.absent x key).mp ⟨j,gap⟩)

theorem unused {a s} (acc : Exact a s ix) (h : Insertion ix lo dst k old) :
    ¬Entry ix i k :=
  noSkip acc h.range (j := lo) ⟨old,h.before,h.inside⟩

end Ghost.Links

#print axioms Ghost.Links.oneKey
#print axioms Ghost.Links.zeroOnly
#print axioms Ghost.Links.bounded
#print axioms Ghost.Links.emptyChain
#print axioms Ghost.Links.updated
#print axioms Ghost.Links.survives
#print axioms Ghost.Links.noSkip
#print axioms Ghost.Links.unused
