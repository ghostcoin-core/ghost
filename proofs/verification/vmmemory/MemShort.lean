import MemLimits

namespace Ghost.VMMemory

-- Bound the *computed* child gas, even if the callback subtracts a
-- base that exceeds the available gas. This is not a transfer to a
-- child. An underfunded frame never reaches the CALL handler.
theorem reserve {room : Nat} (small : room < modulus) :
    share room ≤ modulus - 2^58 := by
  unfold share modulus at *
  omega

theorem offered (available base ask : Nat) :
    callGas available base ask = min ask (share (sub64 available base)) := by
  have fit : sub64 available base < modulus := lowBound _
  simp only [callGas,share]
  split
  next h =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    omega
  next h =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    omega

theorem temporaryBound (available base ask : Nat) (call : Bool) :
    (if call then callGas available base ask else 0) ≤ modulus-2^58 := by
  rw [offered]
  split
  · exact Nat.le_trans (Nat.min_le_right _ _) (reserve (lowBound _))
  · exact Nat.zero_le _

theorem temporaryFits {base pre fixed : Nat} (small : fixed+pre+base < 2^57)
    (available ask : Nat) (call : Bool) :
    let child := if call then callGas available base ask else 0
    base+child < modulus ∧ base+child+pre < modulus ∧ fixed+(base+child+pre) < modulus := by
  have bound := temporaryBound available base ask call
  unfold modulus at *
  omega

theorem callbackShort (m : Memory) (size available pre base fixed : Nat) (call : Bool) (ask : Nat)
    (small : available+pre < modulus) (bill : fixed+pre+base < 2^57) (short : available < base) :
    let child := if call then callGas available base ask else 0
    settle m size available pre base call ask = ⟨.outOfGas,available+pre,m,child⟩ := by
  have fits := temporaryFits bill available ask call
  simp only [settle,lowSmall small,addSome fits.1,addSome fits.2.1]
  rw [useGas,if_pos (by omega)]

variable {op : Op} {a : Args} {c : Context} {m : Memory} {gas : Nat}

-- This result keeps the error-frame observations including the cache
-- and temporary gas state after a failed debit.
theorem dynamicShort (included : op ∈ ops) (ok : Ready m) (fitGas : gas < modulus)
    (small : need a op.shape ≤ cap) (legal : allowed a op.tariff)
    (enough : op.constant + upfront c op.tariff ≤ gas) (short : gas < required op a c m) :
    let available := gas-op.constant-upfront c op.tariff
    let base := delta m (need a op.shape) + additional a c op.tariff
    let child := if isCall op.tariff then min (a 0) (share (available+modulus-base)) else 0
    charge op a c m gas = ⟨.outOfGas,gas-op.constant,cachedOnly m (need a op.shape),child⟩ := by
  intro available base child
  have total := fitsBudget included ok small c
  have sum : op.constant + upfront c op.tariff + base = required op a c m := by
    unfold base required surcharge
    omega
  have less : available < base := by unfold available; omega
  have restored : available + upfront c op.tariff = gas-op.constant := by unfold available; omega
  have safe : available + upfront c op.tariff < modulus := by omega
  have width : op.constant + upfront c op.tariff + base < 2^57 := by omega
  have wrapped : sub64 available base = available+modulus-base := by
    exact lowSmall (by omega)
  have failure := callbackShort (cachedOnly m (need a op.shape)) (align (need a op.shape))
    available (upfront c op.tariff) base op.constant (isCall op.tariff) (a 0) safe width less
  simp only [offered,wrapped,restored] at failure
  simp only [quoted included ok small (by omega : op.constant ≤ gas) (by omega : upfront c op.tariff ≤ gas-op.constant),
    legal,↓reduceIte]
  exact failure

theorem badInit (included : op ∈ ops) (ok : Ready m)
    (small : need a op.shape ≤ cap) (invalid : allowed a op.tariff = false)
    (enough : op.constant + upfront c op.tariff ≤ gas) :
    charge op a c m gas = reject .outOfGas (gas-op.constant-upfront c op.tariff)
      (cachedOnly m (need a op.shape)) := by
  simp [quoted included ok small (by omega : op.constant ≤ gas) (by omega : upfront c op.tariff ≤ gas-op.constant),
    invalid]

end Ghost.VMMemory

#print axioms Ghost.VMMemory.reserve
#print axioms Ghost.VMMemory.offered
#print axioms Ghost.VMMemory.temporaryBound
#print axioms Ghost.VMMemory.temporaryFits
#print axioms Ghost.VMMemory.callbackShort
#print axioms Ghost.VMMemory.dynamicShort
#print axioms Ghost.VMMemory.badInit
