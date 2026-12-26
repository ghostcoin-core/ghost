import Schemes
import IntrinsicRules

namespace Ghost.Intrinsic

open Ghost.TxGate (schemeSizes accountTxVerifyGas accountTxExtraGas bindingExtraGas
  schemeSizesIff verifyGasAligned)

-- A decoded account's lengths have already been checked against its
-- scheme. The binding path uses the size of the verified scheme directly.
def extra (k : Kind) (s : Nat) : Option Nat := do
  let (pk, sig) ← schemeSizes s
  let verify := accountTxVerifyGas s
  if verify = 0 then none else
    match k with
    | .account => some (accountCharge pk sig verify)
    | .binding => some (bindingCharge pk)

theorem schemesAgree (s : Nat) :
    extra .account s = accountTxExtraGas s ∧ extra .binding s = bindingExtraGas s := by
  unfold extra accountTxExtraGas bindingExtraGas
  cases sizes : schemeSizes s with
  | none => simp
  | some pair =>
    obtain ⟨pk, sig⟩ := pair
    have nz := (verifyGasAligned s).mpr (by simp [sizes])
    simp [Nat.ne_of_gt nz, accountCharge, bindingCharge, Ghost.TxGate.nodeAccountTxSigByteGas]

theorem recognized (k : Kind) (s : Nat) :
    (extra k s).isSome = true ↔ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
  change (extra k s).isSome = true ↔
      s = Ghost.TxGate.nodeGhostSchemeMLDSA44 ∨ s = Ghost.TxGate.nodeGhostSchemeSLHDSA ∨
      s = Ghost.TxGate.nodeGhostSchemeMLDSA44Rescue ∨ s = Ghost.TxGate.nodeGhostSchemeSLHDSARescue
  rw [← schemeSizesIff]
  unfold extra
  cases sizes : schemeSizes s with
  | none => simp
  | some pair =>
    have nz := (verifyGasAligned s).mpr (by simp [sizes])
    cases k <;> simp [Nat.ne_of_gt nz]

theorem tariff :
    ([1,2,3,4].map fun s => (extra .account s, extra .binding s)) =
      [(some 62744, some 21024), (some 138240, some 544),
       (some 63256, some 21536), (some 159232, some 21536)] := by decide

theorem extraBounds {k : Kind} {s gas : Nat} (price : extra k s = some gas) :
    544 ≤ gas ∧ gas ≤ 159232 ∧ (k = .account → 62744 ≤ gas) ∧
    (k = .binding → gas ≤ 21536) := by
  have ok := (recognized k s).mp (by simp [price])
  rcases ok with rfl | rfl | rfl | rfl <;> cases k <;>
    cases price <;> decide

theorem shapeWords {s pk sig : Nat} (sizes : schemeSizes s = some (pk, sig)) :
    2 + pk + sig < 2^63 ∧
    accountCharge pk sig (accountTxVerifyGas s) ≤ top ∧ bindingCharge pk ≤ top ∧
    accountCharge pk sig (accountTxVerifyGas s) =
      bindingCharge pk + sig * 16 + accountTxVerifyGas s := by
  have nz := (verifyGasAligned s).mpr (by simp [sizes])
  have plain : extra .account s = some (accountCharge pk sig (accountTxVerifyGas s)) := by
    simp [extra, sizes, Nat.ne_of_gt nz]
  have bound := (extraBounds plain).2.1
  unfold accountCharge bindingCharge top modulus at *
  omega

theorem accountDifference {s pk sig : Nat} (sizes : schemeSizes s = some (pk, sig)) :
    extra .account s = (extra .binding s).map
      (fun gas => gas + sig * 16 + accountTxVerifyGas s) := by
  have nz := (verifyGasAligned s).mpr (by simp [sizes])
  simp [extra, sizes, Nat.ne_of_gt nz, (shapeWords sizes).2.2.2]

def keyPrice (k : Kind) (s pk sig : Nat) : Nat :=
  16 * (2 + pk) + if k = .account then sig * 16 + accountTxVerifyGas s else 0

theorem byScheme (k : Kind) {s pk sig : Nat} (valid : schemeSizes s = some (pk, sig)) :
    extra k s = some (keyPrice k s pk sig) := by
  have nz := (verifyGasAligned s).mpr (by simp [valid])
  cases k <;> simp [extra, keyPrice, valid, Nat.ne_of_gt nz, accountCharge, bindingCharge] <;> omega

end Ghost.Intrinsic

#print axioms Ghost.Intrinsic.schemesAgree
#print axioms Ghost.Intrinsic.recognized
#print axioms Ghost.Intrinsic.tariff
#print axioms Ghost.Intrinsic.extraBounds
#print axioms Ghost.Intrinsic.shapeWords
#print axioms Ghost.Intrinsic.accountDifference
#print axioms Ghost.Intrinsic.byScheme
