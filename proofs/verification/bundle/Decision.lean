import Scan

namespace Ghost.Bundle

variable {σ : Type}

inductive Decision (σ : Type) where
  | structural
  | empty
  | short
  | keep (state : σ)

def decideBundle (pack : Bool) (beta : Nat) (state : σ) (xs : Trace σ) : Decision σ :=
  match scan pack beta ⟨state, 0, 0⟩ xs with
  | none => .structural
  | some a =>
    if a.skipped = xs.length then .empty
    else if pack ∧ a.collected < beta * reserve xs.length then .short
    else .keep a.state

theorem invalidRollback {xs : Trace σ} (h : ¬ harmless xs)
    (pack : Bool) (beta : Nat) (s : σ) : decideBundle pack beta s xs = .structural := by
  rw [decideBundle, abortScan h]

theorem finalDecision {xs : Trace σ} (h : harmless xs) (pack : Bool) (beta : Nat) (s : σ) :
    decideBundle pack beta s xs =
      if skips xs = xs.length then .empty
      else if pack ∧ burned beta (payments xs) < beta * reserve xs.length then .short
      else .keep (retained s (payments xs)) := by
  rw [decideBundle, scanMatches h]
  cases pack <;> simp

theorem noPayer {xs : Trace σ} (h : harmless xs) (empty : payments xs = [])
    (pack : Bool) (beta : Nat) (s : σ) : decideBundle pack beta s xs = .empty := by
  rw [finalDecision h, if_pos ((allSkipped h).mpr empty)]

theorem insufficient {xs : Trace σ} {beta : Nat} (h : harmless xs) (p : payments xs ≠ [])
    (lack : burned beta (payments xs) < beta * reserve xs.length) (s : σ) :
    decideBundle true beta s xs = .short := by
  rw [finalDecision h, if_neg (mt (allSkipped h).mp p), if_pos ⟨rfl, lack⟩]

theorem retainedIff {xs : Trace σ} {s t : σ} {pack : Bool} {beta : Nat} :
    decideBundle pack beta s xs = .keep t ↔
    harmless xs ∧ payments xs ≠ [] ∧
      (pack = true → beta * reserve xs.length ≤ burned beta (payments xs)) ∧
      t = retained s (payments xs) := by
  by_cases ok : harmless xs
  · rw [finalDecision ok]
    have h := allSkipped ok
    split <;> grind
  · simp [invalidRollback ok, ok]

end Ghost.Bundle

#print axioms Ghost.Bundle.invalidRollback
#print axioms Ghost.Bundle.finalDecision
#print axioms Ghost.Bundle.noPayer
#print axioms Ghost.Bundle.insufficient
#print axioms Ghost.Bundle.retainedIff
