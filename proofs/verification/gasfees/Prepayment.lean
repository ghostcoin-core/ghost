import GasRules

namespace Ghost.GasFees

variable {o : Offer} {balance pool : Nat}

-- At the supported fee gate, the maximum exposure includes the value.
-- Only gas at the actual price is debited before the call.
structure Eligible (o : Offer) (balance pool : Nat) : Prop where
  capFits : o.cap < 2^256
  tipFits : o.tip < 2^256
  tipBound : o.tip ≤ o.cap
  baseBound : o.base ≤ o.cap
  exposureFits : required o < 2^256
  funded : required o ≤ balance
  gasRoom : o.limit ≤ pool

theorem accepted : gate o balance pool = .ok ↔ Eligible o balance pool := by
  constructor
  · intro yes
    unfold gate at yes
    repeat (split at yes <;> try contradiction)
    constructor <;> omega
  · rintro ⟨cap, tip, priority, base, size, cost, room⟩
    simp [gate, Nat.not_le.mpr cap, Nat.not_le.mpr tip, Nat.not_lt.mpr priority,
      Nat.not_lt.mpr base, Nat.not_le.mpr size, Nat.not_lt.mpr cost, Nat.not_lt.mpr room]

theorem noPurchase (rejected : gate o balance pool ≠ .ok) :
    buy o balance pool = { status := gate o balance pool, balance, pool } := by
  simp [buy, rejected]

theorem priceIdentity (valid : o.base ≤ o.cap) :
    price o = o.base + effectiveTip o ∧
    o.base ≤ price o ∧ price o ≤ o.cap ∧ effectiveTip o ≤ o.tip := by
  unfold price effectiveTip
  omega

theorem fullTip (room : o.tip + o.base ≤ o.cap) :
    price o = o.tip + o.base ∧ effectiveTip o = o.tip := by
  unfold price effectiveTip
  omega

theorem limitedTip (valid : o.base ≤ o.cap) (tight : o.cap ≤ o.tip + o.base) :
    price o = o.cap ∧ effectiveTip o = o.cap - o.base := by
  unfold price effectiveTip
  omega

theorem exposure (o : Offer) : prepay o + o.value ≤ required o := by
  unfold prepay required price
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) _

theorem prepaidWithRoom (ok : Eligible o balance pool) :
    prepay o + o.value ≤ balance ∧ prepay o < 2^256 ∧
    price o < 2^256 ∧ effectiveTip o < 2^256 := by
  obtain ⟨_, _, cost, tip⟩ := priceIdentity ok.baseBound
  have := exposure o
  obtain ⟨cap, high, _, _, size, paid, _⟩ := ok
  omega

theorem buyExact (ok : Eligible o balance pool) :
    let s := buy o balance pool
    s.status = .ok ∧ s.balance + prepay o = balance ∧ o.value ≤ s.balance ∧
      s.pool + o.limit = pool ∧ s.initial = o.limit ∧ s.left = o.limit := by
  have cash := (prepaidWithRoom ok).1
  have gas := ok.gasRoom
  simp [buy, accepted.mpr ok]
  omega

-- A nil result after the purchase does not undo the working state here.
-- In particular the intrinsic-gas check precedes the intrinsic subtraction.
def enter (o : Offer) (balance pool intrinsic : Nat) : Purchase × Bool :=
  let s := buy o balance pool
  if s.status ≠ .ok ∨ s.left < intrinsic then (s, false)
  else ({s with left := s.left - intrinsic}, true)

theorem intrinsicFailure (ok : Eligible o balance pool) {intrinsic : Nat}
    (short : o.limit < intrinsic) :
    enter o balance pool intrinsic =
      (⟨.ok, balance - prepay o, pool - o.limit, o.limit, o.limit⟩, false) := by
  simp [enter, buy, accepted.mpr ok, short]

theorem intrinsicTaken (ok : Eligible o balance pool) {intrinsic : Nat}
    (fits : intrinsic ≤ o.limit) :
    let after := enter o balance pool intrinsic
    after.2 = true ∧ after.1.initial = o.limit ∧ after.1.left + intrinsic = o.limit := by
  simp [enter, buy, accepted.mpr ok, Nat.not_lt.mpr fits, Nat.sub_add_cancel fits]

-- The checker-error branch returns the whole purchase to the gas pool.
-- The processor discards the failed transaction. No balance rollback is
-- inferred from this gas pool update.
theorem invalidPool (ok : Eligible o balance pool) (fits : pool < 2^64) :
    let s := buy o balance pool
    s.pool + s.initial = pool ∧ s.pool + s.initial < 2^64 := by
  obtain ⟨_, _, _, gas, initial, _⟩ := buyExact ok
  dsimp only
  rw [initial, gas]
  exact ⟨rfl, fits⟩

end Ghost.GasFees

#print axioms Ghost.GasFees.accepted
#print axioms Ghost.GasFees.noPurchase
#print axioms Ghost.GasFees.priceIdentity
#print axioms Ghost.GasFees.fullTip
#print axioms Ghost.GasFees.limitedTip
#print axioms Ghost.GasFees.exposure
#print axioms Ghost.GasFees.prepaidWithRoom
#print axioms Ghost.GasFees.buyExact
#print axioms Ghost.GasFees.intrinsicFailure
#print axioms Ghost.GasFees.intrinsicTaken
#print axioms Ghost.GasFees.invalidPool
