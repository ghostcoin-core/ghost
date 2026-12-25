import BlockGasLayout

namespace Ghost.BlockGas
open Ghost.TxGate

-- Only the success path returns a receipt. A failed credit guard in Go
-- panics. We retain that alternative separately and prove it unreachable.
inductive Outcome where
  | refuse
  | overflow
  | ok (meter : Meter) (receipt : Receipt)
deriving DecidableEq, Repr

def step (m : Meter) (x : Input) : Outcome :=
  match processorRoute x.tx.kind with
  | none => .refuse
  | some handler =>
    let c := nodeCost x handler
    match nodeReserve m.pool c.take with
    | none => .refuse
    | some left =>
      if !x.tx.handlerOK then .refuse
      else match nodeReturn left c.give with
      | none => .overflow
      | some pool =>
        let r := nodeReceipt x.tx.kind m.used c
        .ok ⟨pool, r.total⟩ r

theorem reserveIff (pool amount left : Nat) :
    nodeReserve pool amount = some left ↔ amount ≤ pool ∧ left = pool - amount := by
  unfold nodeReserve
  split <;> simp_all <;> omega

theorem refundIff (pool amount after : Nat) (bound : amount < cap) :
    nodeReturn pool amount = some after ↔ pool + amount < cap ∧ after = pool + amount := by
  unfold nodeReturn
  split <;> simp_all <;> omega

theorem costs (x : Input) (h : admittedTxType x.tx.kind = true) :
    ∃ r, processorRoute x.tx.kind = some r ∧ nodeCost x r = needed x := by
  rcases (admittedIff _).mp h with h|h|h|h|h|h|h|h <;>
    simp [needed, Input.root, Input.account, h, processorRoute, admittedTxType,
      nodeAdmittedTxTypes, isGhostRevealType, nodeRevealTxTypes, nodeCost,
      nodeGhostRevealTxType, nodeGhostDataRevealTxType, nodeGhostAccountTxType,
      nodeGhostPolicyRevealTxType, nodeGhostPolicyActionTxType, nodeGhostBundleTxType,
      nodeGhostPublicRootTxType, nodeGhostBindingTxType]

theorem givesBack (x : Input) (h : x.ready) : (needed x).give ≤ (needed x).take := by
  unfold needed
  split
  · exact Nat.le_refl _
  split
  · exact h.2.2.2 (by assumption)
  · exact Nat.zero_le _

theorem bounded (m : Meter) (n : Nat) (x : Input) (b : m.balanced n) (p : x.fits m) :
    (m.next x).balanced n ∧ (m.next x).used < cap ∧ (m.next x).pool ≤ m.pool ∧
    m.used ≤ (m.next x).used := by
  obtain ⟨_, lim⟩ := p
  unfold Meter.balanced at b
  simp only [Meter.next, Meter.balanced, Cost.net]
  omega

theorem exactStep (m : Meter) (n : Nat) (x : Input) (b : m.balanced n) (p : x.fits m) :
    step m x = .ok (m.next x) (line m x) := by
  obtain ⟨h, limit⟩ := p
  obtain ⟨r, hr, cost⟩ := costs x h.1
  have back := givesBack x h
  have charged := (bounded m n x b ⟨h,limit⟩).2.1
  unfold Meter.balanced at b
  have ok : nodeReturn (m.pool - (needed x).take) (needed x).give =
      some (m.next x).pool := by
    rw [refundIff _ _ _ (by omega)]
    simp only [Meter.next, Cost.net]
    omega
  have deducted := (reserveIff m.pool (needed x).take _).mpr ⟨limit,rfl⟩
  simp only [step, hr, cost, deducted, h.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ok, nodeReceipt, Nat.mod_eq_of_lt (show m.used + (needed x).net < cap from charged)]
  rfl

theorem shortPool (m : Meter) (x : Input) (ready : x.ready) (short : m.pool < (needed x).take) :
    step m x = .refuse := by
  obtain ⟨r, route, cost⟩ := costs x ready.1
  simp [step, route, cost, nodeReserve, short]

theorem noOverflow (m : Meter) (n : Nat) (x : Input) (b : m.balanced n) (h : x.ready) :
    step m x ≠ .overflow := by
  rcases Nat.lt_or_ge m.pool (needed x).take with less | fits
  · simp [shortPool m x h less]
  · simp [exactStep m n x b ⟨h,fits⟩]

theorem mustReserve (m : Meter) (n : Nat) (x : Input) (b : m.balanced n) (h : x.ready)
    (after : Meter) (r : Receipt) :
    step m x = .ok after r ↔
      (needed x).take ≤ m.pool ∧ after = m.next x ∧ r = line m x := by
  rcases Nat.lt_or_ge m.pool (needed x).take with less | fits
  · simp [shortPool m x h less, Nat.not_le.mpr less]
  · simp [exactStep m n x b ⟨h,fits⟩, fits, eq_comm]

end Ghost.BlockGas

#print axioms Ghost.BlockGas.reserveIff
#print axioms Ghost.BlockGas.refundIff
#print axioms Ghost.BlockGas.costs
#print axioms Ghost.BlockGas.givesBack
#print axioms Ghost.BlockGas.bounded
#print axioms Ghost.BlockGas.exactStep
#print axioms Ghost.BlockGas.shortPool
#print axioms Ghost.BlockGas.noOverflow
#print axioms Ghost.BlockGas.mustReserve
