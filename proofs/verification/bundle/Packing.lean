import Decision

namespace Ghost.Bundle

variable {σ : Type} {xs : Trace σ} {s t : σ} {beta : Nat}

theorem acceptedCoverage (ok : decideBundle true beta s xs = .keep t)
    (paid : validPayments beta (payments xs)) :
    let ps := payments xs
    0 < ps.length ∧ ps.length + skips xs = xs.length ∧
    amounts ps = burned beta ps + tips beta ps ∧
    beta * reserve xs.length ≤ burned beta ps ∧
    t = retained s ps := by
  obtain ⟨h, p, c, r⟩ := retainedIff.mp ok
  exact ⟨Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp p), countBodies h, (aggregate paid).1, c rfl, r⟩

theorem replayOfPacked (ok : decideBundle true beta s xs = .keep t) :
    decideBundle false beta s xs = .keep t := by
  obtain ⟨h, p, _, r⟩ := retainedIff.mp ok
  exact retainedIff.mpr ⟨h, p, by simp, r⟩

theorem acceptedBoth (replay : decideBundle false beta s xs = .keep t) :
    decideBundle true beta s xs = .keep t ↔
      beta * reserve xs.length ≤ burned beta (payments xs) := by
  obtain ⟨h, p, _, r⟩ := retainedIff.mp replay
  exact ⟨fun keep => (retainedIff.mp keep).2.2.1 rfl,
    fun cov => retainedIff.mpr ⟨h, p, fun _ => cov, r⟩⟩

theorem enoughSuccesses (h : harmless xs) (fits : reserve xs.length ≤ blockLimit)
    (valid : validPayments beta (payments xs)) (two : 2 ≤ (payments xs).length) :
    decideBundle true beta s xs = .keep (retained s (payments xs)) := by
  have cost : reserve xs.length ≤ 2 * firstGas := Nat.le_trans fits (by decide)
  have k := Nat.mul_le_mul_right beta cost
  rw [Nat.mul_assoc] at k
  have k' := Nat.mul_le_mul_right (firstGas * beta) two
  apply retainedIff.mpr
  refine ⟨h, List.ne_nil_of_length_pos (by omega), fun _ => ?_, rfl⟩
  rw [Nat.mul_comm beta]
  exact Nat.le_trans k (Nat.le_trans k' (aggregate valid).2.1)

theorem noDoubleCharge {p : Payment σ} (positive : 0 < beta)
    (exactRate : price p.reference ≤ beta) :
    decideBundle true beta s [.success p, .skip t] = .short ∧
    decideBundle false beta s [.success p, .skip t] = .keep p.post := by
  constructor
  · refine insufficient (by exact trivial) (by simp [payments]) ?_ _
    simp [payments, burned, burn, Nat.max_eq_left exactRate]
    rw [Nat.mul_comm beta]
    exact singlePaymentShort positive (by decide)
  · exact retainedIff.mpr ⟨trivial, by simp [payments], by simp, rfl⟩

end Ghost.Bundle

#print axioms Ghost.Bundle.acceptedCoverage
#print axioms Ghost.Bundle.replayOfPacked
#print axioms Ghost.Bundle.acceptedBoth
#print axioms Ghost.Bundle.enoughSuccesses
#print axioms Ghost.Bundle.noDoubleCharge
