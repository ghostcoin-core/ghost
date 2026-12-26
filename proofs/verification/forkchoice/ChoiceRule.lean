import ChoiceLayout

namespace Ghost.Choice

theorem missing (x : Race) : (nodeChoice x).pick = none ↔
    x.current = none ∨ x.candidate = none := by
  cases a : x.current <;> cases b : x.candidate <;> simp [nodeChoice, a, b]
  repeat' first | split | rfl | simp

theorem winIff (x : Race) {a b : Nat} (ha : x.current = some a) (hb : x.candidate = some b) :
    (nodeChoice x).pick = some true ↔ wins x a b := by
  simp only [nodeChoice, ha, hb, beq_iff_eq, wins]
  by_cases eq : b = a
  · subst b
    rcases Nat.lt_trichotomy x.nextHeight x.height with below | same | above
    · simp [below]
    · simp [same, prefer]
    · simp [Nat.not_lt.mpr (Nat.le_of_lt above), Nat.ne_of_gt above]
  · simp [eq, Ne.symm eq]

theorem keepIff (x : Race) {a b : Nat} (ha : x.current = some a) (hb : x.candidate = some b) :
    (nodeChoice x).pick = some false ↔ ¬wins x a b := by
  rw [← winIff x ha hb]
  have ok : (nodeChoice x).pick ≠ none := by simp [missing,ha,hb]
  cases h : (nodeChoice x).pick with
  | none => contradiction
  | some v => cases v <;> decide

theorem heavier (x : Race) {a b : Nat} (ha : x.current = some a)
    (hb : x.candidate = some b) (h : a < b) :
    nodeChoice x = {pick := some true} := by
  simp [nodeChoice,ha,hb,h,Nat.ne_of_gt h]

theorem lighter (x : Race) {a b : Nat} (ha : x.current = some a)
    (hb : x.candidate = some b) (h : b < a) :
    nodeChoice x = {pick := some false} := by
  simp [nodeChoice,ha,hb,Nat.ne_of_lt h,Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem equalShorter (x : Race) (a : Nat) (ha : x.current = some a)
    (hb : x.candidate = some a) (h : x.nextHeight < x.height) :
    nodeChoice x = {pick := some true} := by
  simp [nodeChoice,ha,hb,h]

theorem equalTaller (x : Race) (a : Nat) (ha : x.current = some a)
    (hb : x.candidate = some a) (h : x.height < x.nextHeight) :
    nodeChoice x = {pick := some false} := by
  simp [nodeChoice,ha,hb,Nat.ne_of_gt h,Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem bothTie (x : Race) (h : onTie x) :
    nodeChoice x = ⟨some (!(keep x).1 && ((keep x).2 || x.draw)), x.retain.isSome,
        !(keep x).1 && !(keep x).2⟩ := by
  obtain ⟨has,eq,same⟩ := h
  cases a : x.current <;> simp_all [nodeChoice]

theorem compareCalls (x : Race) :
    (nodeChoice x).checked = true ↔ onTie x ∧ x.retain ≠ none := by
  cases ha : x.current <;> cases hb : x.candidate <;> simp [onTie,nodeChoice,ha,hb]
  split
  · split
    · simp_all
      omega
    · split <;> simp_all
      cases x.retain <;> simp
  · simp_all

theorem sampledIff (x : Race) :
    (nodeChoice x).sampled = true ↔ onTie x ∧ keep x = (false,false) := by
  by_cases tie : onTie x
  · rw [bothTie x tie]
    cases h : keep x with
    | mk a b => cases a <;> cases b <;> simp [tie]
  · cases ha : x.current <;> cases hb : x.candidate <;> simp [nodeChoice,ha,hb,tie]
    split
    · split
      · rfl
      · split
        · simp_all [onTie]
        · rfl
    · rfl

theorem noLessWork (x : Race) {a b : Nat} (ha : x.current = some a)
    (hb : x.candidate = some b) (pick : (nodeChoice x).pick = some true) :
    a ≤ b ∧ (a = b → x.nextHeight ≤ x.height) := by
  rw [winIff x ha hb, wins] at pick
  omega

end Ghost.Choice

#print axioms Ghost.Choice.missing
#print axioms Ghost.Choice.winIff
#print axioms Ghost.Choice.keepIff
#print axioms Ghost.Choice.heavier
#print axioms Ghost.Choice.lighter
#print axioms Ghost.Choice.equalShorter
#print axioms Ghost.Choice.equalTaller
#print axioms Ghost.Choice.bothTie
#print axioms Ghost.Choice.compareCalls
#print axioms Ghost.Choice.sampledIff
#print axioms Ghost.Choice.noLessWork
