import MarkerRead

namespace Ghost.MarkerSearch
open Ghost.Quota

theorem lastIndex (h : Hint) (r : Reader) (fuel cap : Nat) :
    markerCount maxHeight h r fuel cap = original (search r maxHeight fuel 0 cap) :=
  noHint _ _ _ _ _ (Or.inr (Or.inr rfl))

theorem freshAttempt (i : Nat) (r : Reader) (fuel cap : Nat) :
    markerCount i cold r fuel cap = original (search r maxHeight fuel 0 cap) :=
  noHint _ _ _ _ _ (Or.inl rfl)

theorem failureLast (r : Reader) (fuel lo hi i : Nat) (fault : r i = .failed)
    (seen : i ∈ (search r maxHeight fuel lo hi).positions) :
    ∃ before, (search r maxHeight fuel lo hi).positions = before ++ [i] := by
  induction fuel generalizing lo hi with
  | zero => simp [search] at seen; split at seen <;> simp [returned,stopped] at seen
  | succ fuel ih =>
    rw [search] at seen ⊢
    split at seen
    · next live =>
      rw [if_pos live]
      dsimp only at seen ⊢
      cases state : r (middle lo hi) with
      | failed =>
        simp [state,add,stopped] at seen
        exact ⟨[],by simp [add,stopped,seen]⟩
      | missing =>
        have other : i ≠ middle lo hi := by intro e; rw [e,state] at fault; contradiction
        simp [state,add,other] at seen
        obtain ⟨before,eq⟩ := ih _ _ seen
        exact ⟨middle lo hi::before,by simp [add,eq]⟩
      | stored n =>
        have other : i ≠ middle lo hi := by intro e; rw [e,state] at fault; contradiction
        by_cases earlier : n ≤ maxHeight
        · simp [state,add,other,earlier] at seen
          obtain ⟨before,eq⟩ := ih _ _ seen
          exact ⟨middle lo hi::before,by simp [add,eq,earlier]⟩
        · simp [state,add,other,earlier] at seen
          obtain ⟨before,eq⟩ := ih _ _ seen
          exact ⟨middle lo hi::before,by simp [add,eq,earlier]⟩
    · contradiction

theorem unobservedFault (old now : Reader) (h : Hint) (fuel cap i : Nat)
    (count : (search old maxHeight fuel 0 cap).count = some h.first)
    (commit : Updated old now h (search old maxHeight fuel 0 cap).positions)
    (fault : now i = .failed) : fresh (search old maxHeight fuel 0 cap).positions h i = true := by
  have untouched : written h i = false := by
    apply Bool.eq_false_iff.mpr
    intro no
    have ok := commit.writes i no
    simp [fault,observe] at ok
  have unknown : i ∉ (search old maxHeight fuel 0 cap).positions := by
    intro visited
    have same := commit.retained i visited untouched
    have bad : old i = .failed := by
      cases state : old i <;> simp [state,fault,observe] at same ⊢
    have failure := readErrorStops bad visited
    rw [count] at failure
    contradiction
  simp [fresh,unknown,untouched]

-- A newly reachable failure remains the final physical probe. The same
-- failed address identifies the original database or decode error.
theorem exactFailure (index : Nat) (h : Hint) (r : Reader) (fuel cap i : Nat) (word : Typed r)
    (ok : bypass h index = false → Valid h r fuel cap)
    (fault : r i = .failed) (seen : i ∈ (search r maxHeight fuel 0 cap).positions) :
    (markerCount index h r fuel cap).logical.count = none ∧
    ∃ before, (markerCount index h r fuel cap).physical = before ++ [i] := by
  refine ⟨by rw [(exactSearch _ _ _ _ _ word ok).1]; exact readErrorStops fault seen,?_⟩
  obtain ⟨prior,last⟩ := failureLast _ _ _ _ _ fault seen
  cases use : bypass h index with
  | true => exact ⟨prior,by simp [markerCount,use,original,last]⟩
  | false =>
    obtain ⟨old,past,count,commit⟩ := ok use
    have freshCell := unobservedFault old r h fuel cap i count commit fault
    rw [probeOrder _ _ _ _ _ _ use past word count commit]
    exact ⟨prior.filter (fresh (search old maxHeight fuel 0 cap).positions h),
      by simp [filtered,last,freshCell]⟩

theorem bounded (index : Nat) (h : Hint) (r : Reader) (word : Typed r)
    (ok : bypass h index = false → Valid h r probes capacity) :
    let trace := markerCount index h r probes capacity
    trace.logical = countAt r maxHeight ∧ trace.physical.length ≤ 33 ∧
      ∀ i ∈ trace.physical, i < 2^32 := by
  obtain ⟨same,sub⟩ := exactSearch _ _ _ _ _ word ok
  have bound := readBound r maxHeight
  exact ⟨same,Nat.le_trans sub.length_le bound.1,fun i mem => bound.2.2 i (sub.subset mem)⟩

theorem countPrefix (index : Nat) (h : Hint) (r : Reader) (endPos : Nat) (word : Typed r)
    (ok : bypass h index = false → Valid h r probes capacity)
    (complete : Prefix r maxHeight endPos) (range : endPos ≤ capacity) :
    (markerCount index h r probes capacity).logical.count = some endPos := by
  rw [(bounded _ _ _ word ok).1]
  exact counts complete range

#print axioms lastIndex
#print axioms freshAttempt
#print axioms failureLast
#print axioms unobservedFault
#print axioms exactFailure
#print axioms bounded
#print axioms countPrefix

end Ghost.MarkerSearch
