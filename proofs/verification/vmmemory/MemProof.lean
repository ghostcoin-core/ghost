import MemCharge

namespace Ghost.VMMemory

variable {op : Op} {a : Args} {c : Context} {m : Memory} {gas : Nat}

theorem calculated (included : op ∈ ops) (ok : Ready m) (fitGas : gas < modulus)
    (small : need a op.shape ≤ cap) (first : op.constant ≤ gas)
    (prepaid : upfront c op.tariff ≤ gas-op.constant) :
    Correct op a c m gas (charge op a c m gas) := by
  have fits : ¬ sizeError op a gas := fun h =>
    (Nat.not_le_of_gt h.2) (Nat.le_trans small ceiling)
  rw [quoted included ok small first prepaid]
  by_cases legal : allowed a op.tariff = true
  · rw [if_pos legal]
    have width : (gas-op.constant-upfront c op.tariff) + upfront c op.tariff < modulus := by omega
    by_cases enough : required op a c m ≤ gas
    · have budget : delta m (need a op.shape) + additional a c op.tariff ≤
                      gas-op.constant-upfront c op.tariff := by
        unfold required surcharge at enough
        omega
      have account : gas-op.constant-upfront c op.tariff -
          (delta m (need a op.shape) + additional a c op.tariff) = gas-required op a c m := by
        unfold required surcharge
        omega
      simp only [settlePaid _ _ _ _ _ _ _ width budget,finish,account]
      exact funded ⟨small,legal,enough⟩
    · have short : gas-op.constant-upfront c op.tariff <
                      delta m (need a op.shape) + additional a c op.tariff := by
        unfold required surcharge at enough
        omega
      obtain ⟨failure,same⟩ := settleShort (cachedOnly m (need a op.shape)) (align (need a op.shape))
        _ _ _ (isCall op.tariff) (a 0) width short
      exact unfunded failure (by rw [same]; rfl) (fun h => enough h.2.2) fits
  · rw [if_neg legal]
    exact unfunded rfl rfl (fun h => legal h.2.1) fits

theorem correct (included : op ∈ ops) (ok : Ready m) (fitGas : gas < modulus) (a : Args) (c : Context) :
    Correct op a c m gas (charge op a c m gas) := by
  by_cases first : op.constant ≤ gas
  · by_cases fits : need a op.shape ≤ modulus-32
    · have safe : ¬ sizeError op a gas := fun h => (Nat.not_le_of_gt h.2) fits
      by_cases prepaid : upfront c op.tariff ≤ gas-op.constant
      · by_cases small : need a op.shape ≤ cap
        · exact calculated included ok fitGas small first prepaid
        · rw [ceilingFailure first fits prepaid (Nat.lt_of_not_le small)]
          exact unfunded rfl rfl (fun h => small h.1) safe
      · rw [coldFailure first fits (Nat.lt_of_not_le prepaid)]
        refine unfunded rfl rfl ?_ safe
        unfold permit required surcharge
        omega
    · have error : sizeError op a gas := ⟨first,Nat.lt_of_not_le fits⟩
      have bad : ¬ permit op a c m gas := fun h => fits (Nat.le_trans h.1 ceiling)
      rw [shapeFailure error]
      constructor <;> simp [reject,bad,error]
  · rw [staticFailure (Nat.lt_of_not_le first)]
    refine unfunded rfl rfl ?_ (fun h => first h.1)
    unfold permit required surcharge
    omega

theorem debit (valid : permit op a c m gas) :
    let out := success op a c m gas
    out.gas + out.child + surcharge op a c + delta m (need a op.shape) = gas := by
  have room := (forwardLe (isCall op.tariff) (gas-required op a c m) (a 0)).1
  have enough := valid.2.2
  simp only [success]
  unfold required at *
  omega

theorem growthFunded (included : op ∈ ops) (ok : Ready m) (fitGas : gas < modulus)
    (growth : m.bytes < (charge op a c m gas).mem.bytes) :
    let out := charge op a c m gas
    out.status = .enter ∧ out.mem = post m (need a op.shape) ∧
      0 < delta m (need a op.shape) ∧
      out.gas + out.child + surcharge op a c + delta m (need a op.shape) = gas := by
  have result := correct included ok fitGas a c
  have enter : (charge op a c m gas).status = .enter := by
    apply Classical.byContradiction
    intro no
    rw [result.stop no] at growth
    omega
  have large : m.bytes < need a op.shape := by
    apply Classical.byContradiction
    intro small
    have old := (unchanged ok (Nat.le_of_not_lt small)).1
    rw [result.exact enter] at growth
    simp [success,old] at growth
  simp only [result.exact enter]
  exact ⟨rfl,rfl,chargePositive ok large,debit (result.funded.mp enter)⟩

theorem stepReady (included : op ∈ ops) (ok : Ready m) (fitGas : gas < modulus)
    (enter : (charge op a c m gas).status = .enter) :
    let out := charge op a c m gas
    Ready out.mem ∧ m.bytes ≤ out.mem.bytes ∧ need a op.shape ≤ out.mem.bytes ∧
      out.gas + out.child + surcharge op a c + delta m (need a op.shape) = gas := by
  have result := correct included ok fitGas a c
  have valid := result.funded.mp enter
  simp only [result.exact enter]
  exact ⟨commitReady ok valid.1,(noShrink m _).1,(noShrink m _).2,debit valid⟩

end Ghost.VMMemory

#print axioms Ghost.VMMemory.calculated
#print axioms Ghost.VMMemory.correct
#print axioms Ghost.VMMemory.debit
#print axioms Ghost.VMMemory.growthFunded
#print axioms Ghost.VMMemory.stepReady
