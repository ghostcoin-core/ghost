import ReadSource

namespace Ghost.Witness

variable {top : Nat} {x y : Id} {s t : Source} {h : Head} {middle : Option Head}

theorem followExact : follow top h middle = some x ↔ Linked top x h middle := by
  unfold follow lead Linked
  split
  · rename_i outside
    have zero : h.height ≠ top := by omega
    have one : h.height ≠ top+1 := by omega
    have two : h.height ≠ top+2 := by omega
    simp [zero,one,two]
  split
  · rename_i a
    simp [a]
  split
  · rename_i b
    simp [b]
  have two : h.height = top+2 := by omega
  simp only [Option.bind_eq_some_iff,readExact]
  have zero : h.height ≠ top := by omega
  have one : h.height ≠ top+1 := by omega
  simp only [zero,one,false_and,false_or]
  rw [and_iff_right two]
  apply exists_congr
  intro m
  constructor
  · rintro ⟨⟨a,b⟩,result⟩
    split at result
    · rename_i facts
      exact ⟨a,b,by omega,facts.2,Option.some.inj result⟩
    · contradiction
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨⟨a,b⟩,?_⟩
    rw [if_pos ⟨by omega,d⟩,e]

def Attested (s : Source) (top : Nat) (id : Id) :=
  s.network = some chainId ∧ ∃ h, current s top = some h ∧ h.checked = true ∧
    Linked top id h s.middle

theorem observedExact : observed s top = some x ↔ Attested s top x := by
  rw [observed,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨h,ok,matchId⟩
    exact ⟨(seen ok).1,h,ok,(seen ok).2,followExact.mp matchId⟩
  · rintro ⟨_,h,ok,_,link⟩
    exact ⟨h,ok,followExact.mpr link⟩

theorem sharedObservation (a : Attested s top x) (b : Attested s top y) : x = y :=
  Option.some.inj ((observedExact.mpr a).symm.trans (observedExact.mpr b))

theorem boundedLead (pass : observed s top = some x) :
    ∃ a, current s top = some a ∧ top ≤ a.height ∧ a.height ≤ top+2 := by
  obtain ⟨_,a,ok,_,link⟩ := observedExact.mp pass
  refine ⟨a,ok,?_⟩
  unfold Linked at link
  omega

def agrees (s t : Source) (top : Nat) (x : Id) :=
  decide (s.origin ≠ t.origin ∧ observed s top = some x ∧ observed t top = some x)

theorem both : agrees s t top x = true ↔
    s.origin ≠ t.origin ∧ Attested s top x ∧ Attested t top x := by
  simp only [agrees,decide_eq_true_eq,observedExact]

theorem noDuplicate (same : s.origin = t.origin) : agrees s t top x = false := by
  simp [agrees,same]

theorem disagreement (diff : observed s top ≠ observed t top) : agrees s t top x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [agrees,decide_eq_true_eq] at h
  exact diff (h.2.1.trans h.2.2.symm)

-- A faithful observation is an explicit premise. Distinct origins
-- alone do not imply separate operators or truthful answers.
theorem faithful (pass : agrees s t top x = true)
    (accurate : Attested s top y ∨ Attested t top y) : x = y := by
  obtain ⟨_,a,b⟩ := both.mp pass
  exact accurate.elim (sharedObservation a) (sharedObservation b)

end Ghost.Witness

#print axioms Ghost.Witness.followExact
#print axioms Ghost.Witness.observedExact
#print axioms Ghost.Witness.sharedObservation
#print axioms Ghost.Witness.boundedLead
#print axioms Ghost.Witness.both
#print axioms Ghost.Witness.noDuplicate
#print axioms Ghost.Witness.disagreement
#print axioms Ghost.Witness.faithful
