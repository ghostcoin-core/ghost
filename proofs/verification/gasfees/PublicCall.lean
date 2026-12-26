import RetainedGas

namespace Ghost.GasFees

open Ghost.Opening (Holder Wallets debit credit updated)
open Ghost.Supply (State Safe Move Steps publicDebit oneMove accountWord)

-- A plain value transfer, optionally followed by code with no other
-- retained account or escrow postings. A failed CALL restores its snapshot.
def payment (s : State) (payer to : Holder) (v : Nat) :=
  publicDebit s payer to v v 0

def kept (o : Offer) (h : Halt) := if h = .success then o.value else 0

def callState (s : State) (payer to : Holder) (o : Offer) (h : Halt) :=
  let before := reserve s payer o
  if h = .success then payment before payer to o.value else before

def applied (s : State) (payer to beneficiary : Holder) (o : Offer) (u : Usage) (h : Halt) :=
  settle (callState s payer to o h) payer beneficiary o u

-- The retained ledger records the value, then the net charge. The actual
-- state transition pays up front, transfers value, refunds, then tips.
def postings (s : State) (payer to beneficiary : Holder) (o : Offer) (u : Usage) (h : Halt) :=
  publicDebit (payment s payer to (kept o h)) payer beneficiary
    (net o u) (reward o u) (burned o u)

variable {xs : List Holder} {s : State} {payer to beneficiary : Holder}
  {o : Offer} {u : Usage} {pool : Nat}

theorem keptBound (o : Offer) (h : Halt) : kept o h ≤ o.value := by
  unfold kept
  split <;> omega

private theorem noValue (s : State) (payer to : Holder) : payment s payer to 0 = s := by
  have same : credit (debit s.accounts payer 0) to 0 = s.accounts := by
    funext k
    by_cases a : k = payer <;> by_cases b : k = to <;> simp_all [debit, credit, updated]
  simp [payment, publicDebit, same]

theorem callRetained (s : State) (payer to : Holder) (o : Offer) (h : Halt) :
    callState s payer to o h = payment (reserve s payer o) payer to (kept o h) := by
  by_cases ok : h = .success <;> simp [callState, kept, ok, noValue]

-- This bound holds at the temporary value credit even if the VM later reverts it.
theorem tentativeWord (start : Safe xs s) (source : payer ∈ xs) (dest : to ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) :
    o.value ≤ (reserve s payer o).accounts payer ∧
    (debit (reserve s payer o).accounts payer o.value) to + o.value < 2^256 := by
  have amount := (prepaidWithRoom ok).1
  have funded : o.value ≤ (reserve s payer o).accounts payer := by
    simp [reserve, debit, updated]
    omega
  have prior := (reserveSafe start source ok).1
  have step : Move xs (reserve s payer o) (payment (reserve s payer o) payer to o.value) :=
    .transfer source dest funded rfl
  have word := accountWord ((oneMove prior step).safe prior) dest
  exact ⟨funded, by simpa only [payment, publicDebit, credit, updated, if_pos rfl] using word⟩

private theorem changeAt {debitValue : Nat} (s : State) (payer to : Holder)
    (paid retired : Nat) (funded : debitValue ≤ s.accounts payer) (k : Holder) :
    (publicDebit s payer to debitValue paid retired).accounts k +
        (if k = payer then debitValue else 0) =
      s.accounts k + (if k = to then paid else 0) := by
  by_cases a : k = payer <;> by_cases b : k = to <;>
    simp_all [publicDebit, credit, debit, updated] <;> omega

private theorem valueCovered (ok : Eligible o (s.accounts payer) pool) (h : Halt) :
    kept o h ≤ (reserve s payer o).accounts payer := by
  have amount := (prepaidWithRoom ok).1
  have := keptBound o h
  simp [reserve, debit, updated]
  omega

theorem chargesCovered (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (to : Holder) (h : Halt) :
    kept o h ≤ s.accounts payer ∧
    net o u ≤ (payment s payer to (kept o h)).accounts payer := by
  have amount := (monetaryWords ok valid).2.2.2.2
  have := keptBound o h
  have covered : kept o h ≤ s.accounts payer := by omega
  have eq := changeAt s payer to (kept o h) 0 covered payer
  rw [if_pos rfl] at eq
  unfold payment
  exact ⟨covered, by omega⟩

-- One equation per address avoids any assumption of distinct parties.
theorem balanceAt (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (to beneficiary : Holder) (h : Halt) (k : Holder) :
    (applied s payer to beneficiary o u h).accounts k +
        (if k = payer then kept o h + net o u else 0) =
      s.accounts k + (if k = to then kept o h else 0) +
        (if k = beneficiary then reward o u else 0) := by
  have before := (prepaidWithRoom ok).1
  have paid := prepaymentSplit valid
  have transfer := changeAt (reserve s payer o) payer to (kept o h) 0 (valueCovered ok h) k
  have initial : (reserve s payer o).accounts k + (if k = payer then prepay o else 0) =
      s.accounts k := by
    by_cases e : k = payer <;> simp [reserve, debit, updated, e] <;> omega
  rw [applied, settleAt, callRetained, payment]
  by_cases same : k = payer <;> simp only [same, if_true, if_false] at * <;> omega

theorem equalsPostings (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (to beneficiary : Holder) (h : Halt) :
    applied s payer to beneficiary o u h = postings s payer to beneficiary o u h := by
  obtain ⟨funded, covered⟩ := chargesCovered ok valid to h
  have same : (applied s payer to beneficiary o u h).accounts =
      (postings s payer to beneficiary o u h).accounts := by
    funext k
    have actual := balanceAt ok valid to beneficiary h k
    have pay := changeAt s payer to (kept o h) 0 funded k
    have fee := changeAt (payment s payer to (kept o h)) payer beneficiary
      (reward o u) (burned o u) covered k
    unfold postings
    unfold payment at *
    by_cases eq : k = payer <;> simp only [eq, if_true, if_false] at * <;> omega
  rw [applied, callRetained] at *
  exact congrArg (fun accounts : Wallets => State.mk accounts s.pool s.slots
    (s.retired + burned o u)) same

theorem ledgerSteps (source : payer ∈ xs) (dest : to ∈ xs) (miner : beneficiary ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit) (h : Halt) :
    Steps xs s (applied s payer to beneficiary o u h) := by
  obtain ⟨funded, covered⟩ := chargesCovered ok valid to h
  rw [equalsPostings ok valid]
  exact .more (.transfer source dest funded rfl)
    (.more (.transfer source miner covered (exactFee ok.baseBound u)) (.done _))

theorem failedCharge (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (to beneficiary : Holder) {h : Halt} (failure : h ≠ .success) :
    applied s payer to beneficiary o u h =
      publicDebit s payer beneficiary (net o u) (reward o u) (burned o u) := by
  rw [equalsPostings ok valid]
  simp [postings, kept, failure, noValue]

theorem selfBeneficiary (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (to : Holder) (h : Halt) :
    (applied s payer to payer o u h).accounts payer + kept o h + burned o u =
      s.accounts payer + (if payer = to then kept o h else 0) := by
  have after := balanceAt ok valid to payer h payer
  rw [if_pos rfl, if_pos rfl, exactFee ok.baseBound] at after
  omega

theorem failedSelf (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (to : Holder) {h : Halt} (failure : h ≠ .success) :
    (applied s payer to payer o u h).accounts payer + burned o u = s.accounts payer := by
  simpa [kept, failure] using selfBeneficiary ok valid to h

end Ghost.GasFees

#print axioms Ghost.GasFees.keptBound
#print axioms Ghost.GasFees.callRetained
#print axioms Ghost.GasFees.tentativeWord
#print axioms Ghost.GasFees.chargesCovered
#print axioms Ghost.GasFees.balanceAt
#print axioms Ghost.GasFees.equalsPostings
#print axioms Ghost.GasFees.ledgerSteps
#print axioms Ghost.GasFees.failedCharge
#print axioms Ghost.GasFees.selfBeneficiary
#print axioms Ghost.GasFees.failedSelf
