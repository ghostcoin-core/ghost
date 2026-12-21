import Match
import Reserve

namespace Ghost.Bundle

/-- Responses at the actual state of each attempted body. A state failure
may have tentative writes. Restoring its snapshot discards all of them. -/
structure Payment (σ : Type) where
  post : σ
  reference : Nat
  amount : Nat

inductive Attempt (σ : Type) where
  | success (p : Payment σ)
  | skip (tentative : σ)
  | fatal

variable {σ : Type}
abbrev Trace (σ : Type) := List (Attempt σ)

def payments : Trace σ → List (Payment σ)
  | [] => []
  | .success p :: xs => p :: payments xs
  | _ :: xs => payments xs

def skips : Trace σ → Nat
  | [] => 0
  | .skip _ :: xs => skips xs + 1
  | _ :: xs => skips xs

def harmless : Trace σ → Prop
  | [] => True
  | .fatal :: _ => False
  | _ :: xs => harmless xs

def retained (s : σ) : List (Payment σ) → σ
  | [] => s
  | p :: ps => retained p.post ps

def burned (beta : Nat) : List (Payment σ) → Nat
  | [] => 0
  | p :: ps => burn p.reference firstGas beta + burned beta ps

def tips (beta : Nat) : List (Payment σ) → Nat
  | [] => 0
  | p :: ps => tip p.reference firstGas beta + tips beta ps

def amounts : List (Payment σ) → Nat
  | [] => 0
  | p :: ps => p.amount + amounts ps

def validPayments (beta : Nat) (ps : List (Payment σ)) : Prop :=
  ∀ p ∈ ps, covered p.reference firstGas beta ∧ p.amount = charge p.reference firstGas

theorem fromWindows {ps : List (Payment σ)} {refs : Nat → Nat} {height beta : Nat}
    (ok : ∀ p ∈ ps, ∃ h, choose refs height firstGas p.amount h ∧
      p.reference = refs h ∧ covered (refs h) firstGas beta) :
    validPayments beta ps := by
  intro p hp
  obtain ⟨h, m, r, cov⟩ := ok p hp
  rw [r]
  exact ⟨cov, (exactMatch m).2.symm⟩

theorem countBodies {xs : Trace σ} (ok : harmless xs) :
    (payments xs).length + skips xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [harmless, payments, skips] at ok ⊢
    · have := ih ok
      omega
    · have := ih ok
      omega

theorem allSkipped {xs : Trace σ} (ok : harmless xs) :
    skips xs = xs.length ↔ payments xs = [] := by
  have := countBodies ok
  rw [← List.length_eq_zero_iff]
  omega

theorem aggregate {beta : Nat} {ps : List (Payment σ)} (valid : validPayments beta ps) :
    amounts ps = burned beta ps + tips beta ps ∧
    ps.length * (firstGas * beta) ≤ burned beta ps ∧
    amounts ps ≤ ps.length * (modulus - 1) := by
  induction ps with
  | nil => simp [amounts, burned, tips]
  | cons p ps ih =>
    obtain ⟨ok, eq⟩ := valid p (by simp)
    have rest := ih fun q h => valid q (by simp [h])
    have := exactSplit ok
    rw [amounts, burned, tips, List.length_cons, Nat.succ_mul, Nat.succ_mul]
    omega

set_option exponentiation.threshold 300 in
theorem sumWithinBounds {beta : Nat} {xs : Trace σ} (declared : xs.length ≤ wireLimit)
    (h : harmless xs) (valid : validPayments beta (payments xs)) :
    burned beta (payments xs) < 2^267 ∧ tips beta (payments xs) < 2^267 := by
  have len : (payments xs).length ≤ wireLimit := by have := countBodies h; omega
  have b := Nat.mul_le_mul_right (modulus - 1) len
  have top : wireLimit * (modulus - 1) < 2^267 := by decide
  have a := aggregate valid
  omega

end Ghost.Bundle

#print axioms Ghost.Bundle.fromWindows
#print axioms Ghost.Bundle.countBodies
#print axioms Ghost.Bundle.allSkipped
#print axioms Ghost.Bundle.aggregate
#print axioms Ghost.Bundle.sumWithinBounds
