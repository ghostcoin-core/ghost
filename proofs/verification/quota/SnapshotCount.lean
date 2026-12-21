import BoundedRead

namespace Ghost.Quota

variable {read : Reader} {height stop lo hi fuel : Nat}

theorem searchCorrect (ok : Prefix read height stop)
    (left : lo ≤ stop) (right : stop ≤ hi) (legal : hi ≤ capacity)
    (enough : hi-lo < 2^fuel) : (search read height fuel lo hi).count = some stop := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at enough
    have a : lo = stop := by omega
    have b : hi = stop := by omega
    rw [a,b,finished]
    rfl
  | succ k ih =>
    rw [search]
    split
    · rename_i live
      have mid := midpoint live
      have bound := halves live enough
      have position := ok (middle lo hi) (by omega)
      dsimp only
      cases state : read (middle lo hi) with
      | failed => exact False.elim (position.1 state)
      | missing =>
        simp [state,visible] at position
        exact ih left (by omega) (by omega) bound.1
      | stored h =>
        simp [state,visible] at position
        by_cases earlier : h ≤ height
        · simp only [earlier,if_true,add]; exact ih (by omega) right legal bound.2
        · simp only [earlier,if_false,add]; exact ih left (by omega) (by omega) bound.1
    · have same : lo = stop := by omega
      rw [same]
      rfl

theorem counts (ok : Prefix read height stop) (bound : stop ≤ capacity) :
    (countAt read height).count = some stop :=
  searchCorrect ok (Nat.zero_le _) bound (Nat.le_refl _) (by simpa using production.2.2)

theorem readBound (read : Reader) (height : Nat) :
    (countAt read height).positions.length ≤ 33 ∧
    (countAt read height).fetched ≤ (countAt read height).positions.length ∧
    ∀ i ∈ (countAt read height).positions, i < 2^32 := by
  have h := alwaysBounded read height probes 0 capacity
  exact ⟨h.1,h.2.1,fun i mem => (h.2.2 i mem).2⟩

theorem readErrorStops {i : Nat} (fault : read i = .failed)
    (visited : i ∈ (search read height fuel lo hi).positions) :
    (search read height fuel lo hi).count = none := by
  induction fuel generalizing lo hi with
  | zero =>
    simp [search] at visited
    split at visited <;> simp [returned,stopped] at visited
  | succ k ih =>
    rw [search] at visited ⊢
    by_cases active : lo < hi
    · simp only [if_pos active] at visited ⊢
      cases value : read (middle lo hi) with
      | failed => rfl
      | missing =>
        have diff : i ≠ middle lo hi := by intro eq; rw [eq,value] at fault; contradiction
        simp [value,add,diff] at visited
        exact ih visited
      | stored h =>
        have diff : i ≠ middle lo hi := by intro eq; rw [eq,value] at fault; contradiction
        by_cases earlier : h ≤ height
        · simp [value,earlier,add,diff] at visited ⊢
          exact ih visited
        · simp [value,earlier,add,diff] at visited ⊢
          exact ih visited
    · simp [active,returned] at visited

theorem firstFailure (height : Nat) :
    countAt (fun _ => .failed) height = ⟨none,[2147483648],0⟩ := by rfl

theorem noScan (a b c d : Reader) (height : Nat) :
    (countAt a height).positions.length + (countAt b height).positions.length +
      (countAt c height).positions.length + (countAt d height).positions.length ≤ 132 := by
  have := (readBound a height).1
  have := (readBound b height).1
  have := (readBound c height).1
  have := (readBound d height).1
  omega

end Ghost.Quota

#print axioms Ghost.Quota.searchCorrect
#print axioms Ghost.Quota.counts
#print axioms Ghost.Quota.readBound
#print axioms Ghost.Quota.readErrorStops
#print axioms Ghost.Quota.firstFailure
#print axioms Ghost.Quota.noScan
