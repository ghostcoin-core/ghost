import MemMath

namespace Ghost.VMMemory

def share (room : Nat) := room - room/64

def forward (call : Bool) (room ask : Nat) := if call then min ask (share room) else 0

theorem forwardLe (call : Bool) (room ask : Nat) :
    forward call room ask ≤ room ∧ forward call room ask ≤ ask := by
  unfold forward share
  split <;> omega

theorem limited (room ask : Nat) :
    forward true room ask + room/64 ≤ room ∧
      (share room ≤ ask → forward true room ask + room/64 = room) := by
  simp only [forward,share,↓reduceIte]
  omega

theorem childExact {available base : Nat} (ask : Nat) (fits : available < modulus)
    (funded : base ≤ available) : callGas available base ask = min ask (share (available-base)) := by
  rw [callGas,subSmall fits funded]
  unfold share
  split
  next high =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at high
    omega
  next low =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at low
    omega

theorem paidChild {available base : Nat} (call : Bool) (ask : Nat) (fits : available < modulus)
    (funded : base ≤ available) :
    (if call then callGas available base ask else 0) = forward call (available-base) ask := by
  rw [forward,childExact ask fits funded]

theorem nonzeroResize (m : Memory) (n : Nat) :
    (if n > 0 then resize m n else m) = resize m n := by
  by_cases zero : n = 0
  · subst n
    simp [resize]
  · rw [if_pos (by omega)]

theorem settlePaid (m : Memory) (size available pre base : Nat) (call : Bool) (ask : Nat)
    (small : available+pre < modulus) (enough : base ≤ available) :
    let given := forward call (available-base) ask
    settle m size available pre base call ask =
      ⟨.enter,available-base-given,resize m size,given⟩ := by
  intro given
  have within : given ≤ available-base := (forwardLe _ _ _).1
  have child := paidChild call ask (by omega : available < modulus) enough
  have restored := lowSmall small
  have inner : base + given < modulus := by omega
  have total : base + given + pre < modulus := by omega
  have spend : useGas (available+pre) (base+given+pre) = some (available-base-given) :=
    paid.mpr (by omega)
  unfold given at inner total spend ⊢
  simp only [settle,child,addSome inner,restored,addSome total,spend,nonzeroResize]

-- If the call base was not affordable, the uint64 availability
-- subtraction in the callback need not be an ordinary subtraction.
-- No choice of the resulting child quote can fund this instruction.
theorem settleShort (m : Memory) (size available pre base : Nat) (call : Bool) (ask : Nat)
    (small : available+pre < modulus) (short : available < base) :
    let out := settle m size available pre base call ask
    out.status = .outOfGas ∧ out.mem = m := by
  let child := if call then callGas available base ask else 0
  have spend : useGas (available+pre) (base+child+pre) = none := by
    rw [useGas,if_pos (by omega)]
  by_cases inner : base+child < modulus
  · by_cases total : base+child+pre < modulus
    · unfold child at inner total spend
      simp [settle,lowSmall small,addSome inner,addSome total,spend]
    · unfold child at inner total
      simp [settle,addExact,inner,total]
  · unfold child at inner
    simp [settle,addExact,inner]

end Ghost.VMMemory

#print axioms Ghost.VMMemory.forwardLe
#print axioms Ghost.VMMemory.limited
#print axioms Ghost.VMMemory.childExact
#print axioms Ghost.VMMemory.paidChild
#print axioms Ghost.VMMemory.nonzeroResize
#print axioms Ghost.VMMemory.settlePaid
#print axioms Ghost.VMMemory.settleShort
