import PublicWindow

namespace Ghost.Witness

variable {x : Window}

theorem signedBound (x : Window) (positive : x.saved < x.total) :
    signedPeriods x * (x.difficulty : Int) ≤ multiplier * extra x ↔
    due x ≤ 4 * (x.total - x.saved) := by
  unfold due extra multiplier
  by_cases past : x.start+drift ≤ x.clock
  · rw [pastClock x past,← Int.natCast_mul]
    omega
  · obtain ⟨le,no⟩ := nearClock x (by omega)
    have zero := Int.mul_nonpos_of_nonpos_of_nonneg le (Int.natCast_nonneg x.difficulty)
    rw [no,Nat.zero_mul]
    omega

theorem required (x : Window) :
    0 < extra x ∧ signedPeriods x * (x.difficulty : Int) ≤ multiplier * extra x ↔
      x.saved + minimum x ≤ x.total := by
  by_cases positive : x.saved < x.total
  · rw [signedBound x positive]
    unfold minimum extra
    omega
  · unfold minimum extra
    omega

theorem accept (x : Window) : checkTipWork x = true ↔
    Timely x ∧ x.saved + minimum x ≤ x.total := by
  simp only [checkTipWork,Bool.and_eq_true,decide_eq_true_eq,exactTime,required]

theorem positiveWork (pass : checkTipWork x = true) : x.saved < x.total := by
  obtain ⟨_,room⟩ := (accept x).mp pass
  unfold minimum at room
  omega

theorem rate (pass : checkTipWork x = true) :
    periods x * x.difficulty ≤ 4 * (x.total - x.saved) := by
  obtain ⟨_,room⟩ := (accept x).mp pass
  unfold minimum due at room
  omega

theorem fullWindow (time : Timely x) : periods x ≤ 1023 := by
  unfold Timely at time
  unfold periods drift blockTime
  omega

theorem staleStart (old : x.start+30720 < x.clock) : checkTipWork x = false := by
  have h := accept x
  unfold Timely at h
  exact Bool.eq_false_iff.mpr (fun ok => by have := h.mp ok; omega)

theorem staleTip (old : x.tip+600 < x.clock) : checkTipWork x = false := by
  have h := accept x
  unfold Timely at h
  exact Bool.eq_false_iff.mpr (fun ok => by have := h.mp ok; omega)

theorem firstEnough (time : Timely x) :
    checkTipWork {x with total := x.saved+minimum x} = true ∧
    checkTipWork {x with total := x.saved+minimum x-1} = false := by
  have pos : 0 < minimum x := by unfold minimum; omega
  refine ⟨(accept _).mpr ⟨time,Nat.le_refl _⟩,Bool.eq_false_iff.mpr ?_⟩
  intro hit
  have room : x.saved + minimum x ≤ x.saved + minimum x - 1 := ((accept _).mp hit).2
  omega

theorem earlyThreshold (time : x.clock < x.start + 60) : minimum x = 1 := by
  unfold minimum due periods drift blockTime
  rw [show (x.clock - x.start - 30) / 30 = 0 by omega]
  simp

end Ghost.Witness

#print axioms Ghost.Witness.signedBound
#print axioms Ghost.Witness.required
#print axioms Ghost.Witness.accept
#print axioms Ghost.Witness.positiveWork
#print axioms Ghost.Witness.rate
#print axioms Ghost.Witness.fullWindow
#print axioms Ghost.Witness.staleStart
#print axioms Ghost.Witness.staleTip
#print axioms Ghost.Witness.firstEnough
#print axioms Ghost.Witness.earlyThreshold
