import Outcomes

namespace Ghost.Bundle

structure Accumulator (σ : Type) where
  state : σ
  skipped : Nat
  collected : Nat

variable {σ : Type}

def scan (pack : Bool) (beta : Nat) (a : Accumulator σ) : Trace σ → Option (Accumulator σ)
  | [] => some a
  | .fatal :: _ => none
  | .skip _ :: xs => scan pack beta {a with skipped := a.skipped + 1} xs
  | .success p :: xs =>
    scan pack beta ⟨p.post, a.skipped,
      if pack then a.collected + burn p.reference firstGas beta else a.collected⟩ xs

theorem abortScan {xs : Trace σ} (bad : ¬ harmless xs)
    (pack : Bool) (beta : Nat) (a : Accumulator σ) :
    scan pack beta a xs = none := by
  induction xs generalizing a with
  | nil => exact False.elim (bad trivial)
  | cons x xs ih =>
    cases x with
    | fatal => rfl
    | success p => exact ih bad _
    | skip _ => exact ih bad _

theorem scanMatches {xs : Trace σ} (ok : harmless xs)
    (pack : Bool) (beta : Nat) (a : Accumulator σ) :
    scan pack beta a xs = some
      ⟨retained a.state (payments xs), a.skipped + skips xs,
       if pack then a.collected + burned beta (payments xs) else a.collected⟩ := by
  induction xs generalizing a with
  | nil => simp [scan, skips, payments, retained, burned]
  | cons x xs ih =>
    cases x with
    | fatal => exact False.elim ok
    | success p =>
      rw [scan, ih ok]
      simp only [payments, retained, burned, skips]
      cases pack <;> simp [Nat.add_assoc]
    | skip _ =>
      rw [scan, ih ok]
      simp [skips, payments, Nat.add_right_comm a.skipped 1, Nat.add_assoc]

theorem noTentativeWrites (s t : σ) (pack : Bool) (beta : Nat)
    (a : Accumulator σ) (xs : Trace σ) :
    scan pack beta a (.skip s :: xs) = scan pack beta a (.skip t :: xs) := rfl

end Ghost.Bundle

#print axioms Ghost.Bundle.abortScan
#print axioms Ghost.Bundle.scanMatches
#print axioms Ghost.Bundle.noTentativeWrites
