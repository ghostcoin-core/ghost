import PublicCall

namespace Ghost.GasFees

open Ghost.Opening (Holder totalOf)
open Ghost.Supply (State Safe Steps stock publicDebit sequenceCovered)

variable {xs : List Holder} {s : State} {payer to beneficiary : Holder}
  {o : Offer} {u : Usage} {pool : Nat}

-- After the value transfer, gas refund and priority credit, the only
-- decrease in aggregate public balances is the base component.
theorem circulating (start : Safe xs s) (source : payer ∈ xs)
    (dest : to ∈ xs) (miner : beneficiary ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit) (h : Halt) :
    let after := applied s payer to beneficiary o u h
    Safe xs after ∧ totalOf after.accounts xs + burned o u = totalOf s.accounts xs := by
  have same := sequenceCovered start (ledgerSteps source dest miner ok valid h)
  refine ⟨same.safe start, ?_⟩
  have eq := same.equal
  simp only [stock, applied, callRetained, payment, publicDebit, reserve, settle] at eq ⊢
  omega

-- A top-level interpreter REVERT restores a snapshot with refund counter
-- zero and preserves the remaining gas. It retains no transferred value.
theorem revertedGas (ok : Eligible o (s.accounts payer) pool) (to beneficiary : Holder)
    (left : Nat) (valid : left ≤ o.limit) :
    let u : Usage := ⟨left, 0⟩
    let used := o.limit - left
    charged o u = used ∧ refund o u = 0 ∧ returnValue o u = left * price o ∧
    applied s payer to beneficiary o u .reverted =
      publicDebit s payer beneficiary (used * price o) (used * effectiveTip o) (used * o.base) := by
  obtain ⟨zero, exactUsed, back⟩ := noCounter o left
  refine ⟨exactUsed, zero, back, ?_⟩
  rw [failedCharge (u := ⟨left, 0⟩) ok valid _ _ (by decide)]
  simp only [net, reward, burned, exactUsed]

-- A non-REVERT interpreter error consumes the remaining gas and restores
-- the same zero refund counter. The full initial debit is then charged.
theorem exceptionalGas (ok : Eligible o (s.accounts payer) pool) (to beneficiary : Holder) :
    let u : Usage := ⟨0, 0⟩
    charged o u = o.limit ∧ returnValue o u = 0 ∧
    applied s payer to beneficiary o u .exceptional =
      publicDebit s payer beneficiary (prepay o) (o.limit * effectiveTip o) (o.limit * o.base) := by
  obtain ⟨full, zero, amount⟩ := exhausted o
  refine ⟨full, zero, ?_⟩
  rw [failedCharge (u := ⟨0, 0⟩) ok (Nat.zero_le _) _ _ (by decide)]
  simp only [amount, reward, burned, full]

-- Link a receipt and its retained ledger postings at the processor boundary.
theorem accountStep (source : payer ∈ xs) (dest : to ∈ xs) (miner : beneficiary ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (h : Halt) {before limit : Nat} (allocated : before + pool = limit) (word : limit < 2^64) :
    Steps xs s (applied s payer to beneficiary o u h) ∧
    before + charged o u < 2^64 ∧
    before + charged o u + returnGas o u (buy o (s.accounts payer) pool).pool = limit :=
  ⟨ledgerSteps source dest miner ok valid h, receiptBudget ok valid allocated word⟩

end Ghost.GasFees

#print axioms Ghost.GasFees.circulating
#print axioms Ghost.GasFees.revertedGas
#print axioms Ghost.GasFees.exceptionalGas
#print axioms Ghost.GasFees.accountStep
