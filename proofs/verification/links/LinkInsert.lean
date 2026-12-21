import IndexKeys

namespace Ghost.Links
open Opening

variable {ix : Index} {lo dst k v : Nat} {old : Cell}

theorem linkInsert {a s} (acc : Exact a s ix) (chain : Chain ix)
    (h : Insertion ix lo dst k old) : Chain (insertCell ix lo dst k v old) := by
  constructor
  · exact survives h chain.base
  · intro i j x left right
    rcases (updated h).mp left with ⟨rfl,rfl⟩ | first
    · rcases (updated h).mp right with ⟨eq,_⟩ | other
      · exact eq.symm
      · exact False.elim (unused acc h other)
    · rcases (updated h).mp right with ⟨_,rfl⟩ | other
      · exact False.elim (unused acc h first)
      · exact chain.unique i j x first other
  · intro i c found
    have prior := chain.linked lo old h.before
    unfold insertCell at found
    split at found
    · cases found
      exact ⟨h.range.2,h.inside.2,survives h prior.2.2⟩
    · split at found
      · cases found
        exact ⟨prior.1,.inl h.inside.1,(updated h).mpr (.inl ⟨rfl,rfl⟩)⟩
      · obtain ⟨small,grows,next⟩ := chain.linked i c found
        exact ⟨small,grows,survives h next⟩

theorem allLinked {a s} (history : Indexed a s ix) : Chain ix := by
  induction history with
  | start extra => exact emptyChain extra
  | write prior plan _ _ ih => exact linkInsert (indexAgreement prior) ih plan
  | unchanged _ _ ih => exact ih

theorem parity {a s x} (history : Indexed a s ix) (key : positive x) :
    (∃ i, Entry ix i x) ↔ ¬vacant s a x := by
  rw [←(indexAgreement history).present x key]
  constructor
  · rintro ⟨i,c,e,rfl⟩
    exact ⟨c.extra,i,c,e,rfl,rfl⟩
  · rintro ⟨_,i,c,e,rfl,_⟩
    exact ⟨i,c,e,rfl⟩

theorem onePosition {a s x} (history : Indexed a s ix) (key : positive x)
    (taken : ¬vacant s a x) :
    ∃ i, Entry ix i x ∧ i ≠ 0 ∧ ∀ j, Entry ix j x → i = j := by
  have chain := allLinked history
  obtain ⟨i,h⟩ := (parity history key).mpr taken
  exact ⟨i,h,fun e => (Nat.ne_of_gt key.1) ((zeroOnly chain h).mp e),
    fun j => chain.unique i j x h⟩

theorem oneExtra {a s x y z} (history : Indexed a s ix)
    (first : Stored ix x y) (second : Stored ix x z) : y = z := by
  obtain ⟨i,c,e,ck,rfl⟩ := first
  obtain ⟨j,d,f,dk,rfl⟩ := second
  have same := (allLinked history).unique i j x ⟨c,e,ck⟩ ⟨d,f,dk⟩
  rw [same,f] at e
  cases e
  rfl

theorem lastLink {i c} (chain : Chain ix) (entry : ix i = some c) :
    c.next = 0 ↔ c.nextIndex = 0 := (zeroOnly chain (chain.linked i c entry).2.2).symm

theorem doesNotMove {i c} (h : Insertion ix lo dst k old) (prior : ix i = some c) :
    ∃ d, insertCell ix lo dst k v old i = some d ∧ d.key = c.key ∧ d.extra = c.extra := by
  have away : i ≠ dst := by
    intro e
    rw [e,h.fresh] at prior
    contradiction
  by_cases low : i = lo
  · subst i
    rw [h.before] at prior
    cases prior
    exact ⟨{old with next := k, nextIndex := dst},by simp [insertCell,away],rfl,rfl⟩
  exact ⟨c,by simp [insertCell,away,low,prior],rfl,rfl⟩

end Ghost.Links

#print axioms Ghost.Links.linkInsert
#print axioms Ghost.Links.allLinked
#print axioms Ghost.Links.parity
#print axioms Ghost.Links.onePosition
#print axioms Ghost.Links.oneExtra
#print axioms Ghost.Links.lastLink
#print axioms Ghost.Links.doesNotMove
