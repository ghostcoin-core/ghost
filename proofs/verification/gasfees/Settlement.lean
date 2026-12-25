import Prepayment

namespace Ghost.GasFees

variable {o : Offer} {u : Usage} {balance pool : Nat}

-- The two parts of the net debit. The node credits just the priority
-- payment. The remainder leaves circulating balances.
def net (o : Offer) (u : Usage) := charged o u * price o
def burned (o : Offer) (u : Usage) := charged o u * o.base

theorem refundExact (o : Offer) (u : Usage) :
    refund o u = min u.counter (gross o u / 5) := by
  simp only [refund, quotient]
  split <;> omega

theorem refundGreatest (o : Offer) (u : Usage) (n : Nat) :
    n ≤ refund o u ↔ n ≤ u.counter ∧ 5 * n ≤ gross o u := by
  rw [refundExact]
  omega

theorem gasIdentity (valid : u.left ≤ o.limit) :
    refund o u ≤ u.counter ∧ 5 * refund o u ≤ gross o u ∧
    remaining o u ≤ o.limit ∧ charged o u + refund o u = gross o u ∧
    charged o u + remaining o u = o.limit ∧
    4 * gross o u ≤ 5 * charged o u := by
  have cap := (refundGreatest o u (refund o u)).mp (Nat.le_refl _)
  unfold charged remaining
  unfold gross gasUsed at *
  omega

theorem intrinsicBound {intrinsic : Nat} (within : u.left + intrinsic ≤ o.limit) :
    intrinsic ≤ gross o u ∧ 4 * intrinsic ≤ 5 * charged o u := by
  have bound := (gasIdentity (o := o) (u := u) (by omega)).2.2.2.2.2
  unfold gross gasUsed at *
  omega

theorem gasWords (ok : Eligible o balance pool) (word : pool < 2^64)
    (valid : u.left ≤ o.limit) :
    u.left < 2^64 ∧ gross o u < 2^64 ∧ refund o u < 2^64 ∧
    remaining o u < 2^64 ∧ charged o u < 2^64 := by
  have gas := ok.gasRoom
  have bounds := gasIdentity valid
  unfold gross gasUsed at *
  omega

-- The returned gas becomes available to the next transaction. The sum
-- cannot trip GasPool.AddGas's overflow check.
theorem poolIdentity (ok : Eligible o balance pool) (word : pool < 2^64)
    (valid : u.left ≤ o.limit) :
    let after := returnGas o u (buy o balance pool).pool
    after + charged o u = pool ∧ after < 2^64 ∧
    (buy o balance pool).pool ≤ (2^64 - 1) - remaining o u := by
  have start := (buyExact ok).2.2.2.1
  have done := (gasIdentity valid).2.2.2.2.1
  dsimp only [returnGas]
  omega

theorem receiptBudget (ok : Eligible o balance pool) (valid : u.left ≤ o.limit)
    {before limit : Nat} (allocated : before + pool = limit) (word : limit < 2^64) :
    before + charged o u < 2^64 ∧
    before + charged o u + returnGas o u (buy o balance pool).pool = limit := by
  have after := (poolIdentity ok (by omega) valid).1
  omega

theorem exactFee (eligible : o.base ≤ o.cap) (u : Usage) :
    net o u = reward o u + burned o u := by
  unfold net reward burned
  rw [(priceIdentity eligible).1, Nat.mul_add, Nat.add_comm]

theorem prepaymentSplit (valid : u.left ≤ o.limit) :
    prepay o = returnValue o u + net o u := by
  unfold returnValue net prepay
  rw [← Nat.add_mul, Nat.add_comm (remaining o u), (gasIdentity valid).2.2.2.2.1]

theorem refundAndFee (eligible : o.base ≤ o.cap) (valid : u.left ≤ o.limit) :
    prepay o = returnValue o u + reward o u + burned o u := by
  rw [prepaymentSplit valid, exactFee eligible, Nat.add_assoc]

theorem monetaryWords (ok : Eligible o balance pool) (valid : u.left ≤ o.limit) :
    returnValue o u < 2^256 ∧ net o u < 2^256 ∧ reward o u < 2^256 ∧
    burned o u < 2^256 ∧ net o u + o.value ≤ balance := by
  have limit := prepaidWithRoom ok
  have amount := prepaymentSplit valid
  have fees := exactFee ok.baseBound u
  omega

theorem noCounter (o : Offer) (left : Nat) :
    refund o ⟨left, 0⟩ = 0 ∧ charged o ⟨left, 0⟩ = o.limit - left ∧
    returnValue o ⟨left, 0⟩ = left * price o := by
  simp [charged, gasUsed, returnValue, remaining, refundExact]

theorem exhausted (o : Offer) :
    charged o ⟨0, 0⟩ = o.limit ∧ returnValue o ⟨0, 0⟩ = 0 ∧
    net o ⟨0, 0⟩ = prepay o := by
  simp [net, prepay, (noCounter o 0).2.1, (noCounter o 0).2.2]

end Ghost.GasFees

#print axioms Ghost.GasFees.refundExact
#print axioms Ghost.GasFees.refundGreatest
#print axioms Ghost.GasFees.gasIdentity
#print axioms Ghost.GasFees.intrinsicBound
#print axioms Ghost.GasFees.gasWords
#print axioms Ghost.GasFees.poolIdentity
#print axioms Ghost.GasFees.receiptBudget
#print axioms Ghost.GasFees.exactFee
#print axioms Ghost.GasFees.prepaymentSplit
#print axioms Ghost.GasFees.refundAndFee
#print axioms Ghost.GasFees.monetaryWords
#print axioms Ghost.GasFees.noCounter
#print axioms Ghost.GasFees.exhausted
