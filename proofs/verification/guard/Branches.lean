import Deadline

namespace Ghost.Guard

def allowsPay (w : World) : Prop :=
  36 = w.size ∧ 1741957771 = tag w ∧ w.accept (slotMessage w) = true ∧
  ready w ∧ instr w < 2^160 ∧ w.accept (payMessage w) = true

def allowsRecommit (w : World) : Prop :=
  516 = w.size ∧ 3585260519 = tag w ∧ 96 = w.data 68 ∧ 380 = w.data 100 ∧
  w.accept markerMessage = true ∧ w.accept settleMessage = true ∧
  w.accept (recommitMessage w) = true

theorem exactlyTwoPaths (w : World) (t : State) :
    run w = some t ↔
      (allowsPay w ∧ paid w = t) ∨ (allowsRecommit w ∧ recommitted w = t) := by
  rw [dispatch]
  unfold allowsPay allowsRecommit
  split
  · rw [releaseExact]
    grind
  · split
    · rw [cancelPath]
      grind
    · grind

theorem distinctEnds (w : World) : paid w ≠ recommitted w := by
  intro h
  have h' := congrArg (fun s => s.calls.length) h
  exact absurd (show 2 = 3 from h') (by decide)

theorem paysIff (w : World) : run w = some (paid w) ↔ allowsPay w := by
  rw [exactlyTwoPaths]
  simp [Ne.symm (distinctEnds w)]

theorem recommitsIff (w : World) : run w = some (recommitted w) ↔ allowsRecommit w := by
  rw [exactlyTwoPaths]
  simp [distinctEnds w]

theorem exclusive (w : World) : ¬(allowsPay w ∧ allowsRecommit w) := by
  rintro ⟨a, b⟩
  exact distinctEnds w (Option.some.inj (((paysIff w).mpr a).symm.trans ((recommitsIff w).mpr b)))

def writesNative (m : Message) := !m.readOnly

theorem oneWrite {w : World} {t : State} (ok : run w = some t) :
    (t.calls.filter writesNative = [payMessage w] ∨
      t.calls.filter writesNative = [recommitMessage w]) ∧
    (∀ m ∈ t.calls, m.value = 0 ∧ m.target = 96) ∧ t.stack = [] := by
  rcases (exactlyTwoPaths w t).mp ok with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · refine ⟨.inl rfl, ?_, rfl⟩
    simp [paid, payMessage, slotMessage]
  · refine ⟨.inr rfl, ?_, rfl⟩
    simp [recommitted, recommitMessage, settleMessage, markerMessage]

theorem bothFloors {w : World} (ok : run w = some (paid w)) :
    height w + 8640 ≤ w.number ∧ openedAt w + 259200 ≤ w.timestamp ∧
    instr w < 2^160 := by
  obtain ⟨_, _, _, h, clean, _⟩ := (paysIff w).mp ok
  exact ⟨h.2.1, h.2.2.2, clean⟩

theorem outsideAction {w : World} (off : w.accept markerMessage = false) :
    run w ≠ some (recommitted w) := by
  intro success
  have live := ((recommitsIff w).mp success).2.2.2.2.1
  exact Bool.false_ne_true (off.symm.trans live)

end Ghost.Guard

#print axioms Ghost.Guard.exactlyTwoPaths
#print axioms Ghost.Guard.distinctEnds
#print axioms Ghost.Guard.paysIff
#print axioms Ghost.Guard.recommitsIff
#print axioms Ghost.Guard.exclusive
#print axioms Ghost.Guard.oneWrite
#print axioms Ghost.Guard.bothFloors
#print axioms Ghost.Guard.outsideAction
