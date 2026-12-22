import Std

namespace Ghost.Display

-- An append includes its location, the leaf, the complete note and
-- optional salt. Markers are checked separately against the selected chain.
structure AppendRecord where
  tree : Nat
  position : Nat
  leaf : List UInt8
  note : List UInt8
  salt : Option (List UInt8)
  deriving DecidableEq

-- The receipt comparison consumes one entry from each stream per step.
-- In particular the shorter stream cannot end the check successfully.
def matchesReceipts : List AppendRecord → List AppendRecord → Bool
  | [], [] => true
  | a :: xs, b :: ys => decide (a = b) && matchesReceipts xs ys
  | _, _ => false

-- A page accepted anywhere in a scan agrees with the corresponding slice
-- of the current receipts, even if its siblings came from another source.
-- This argument needs no assumption that page roots bind notes or salts.
theorem checkedSlice (before page after receipts : List AppendRecord)
    (ok : matchesReceipts (before ++ page ++ after) receipts = true) :
    (receipts.drop before.length).take page.length = page := by
  have exactStream : ∀ xs ys, matchesReceipts xs ys = true → xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys; cases ys <;> simp [matchesReceipts]
    | cons x xs ih =>
      intro ys
      cases ys with
      | nil => simp [matchesReceipts]
      | cons y ys =>
        simp only [matchesReceipts, Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨rfl, rest⟩
        rw [ih ys rest]
  rw [← exactStream _ _ ok, List.append_assoc]
  simp

end Ghost.Display

#print axioms Ghost.Display.checkedSlice
