import Blocks

namespace Ghost.Supply

open Ghost.Opening (Holder Wallets totalOf amountWithin)
open Ghost.Emission

variable {p : Profile} {xs : List Holder} {start : Wallets} {n : Nat} {s t : State}

def circulating (xs : List Holder) (s : State) :=
  totalOf s.accounts xs + (s.pool.incoming - s.pool.outgoing) + Escrow.reserve s.slots

theorem retainedEquation (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) :
    s.pool.outgoing ≤ s.pool.incoming ∧ s.pool.held = Escrow.reserve s.slots ∧
    circulating xs s + s.retired = totalOf start xs + issued p n := by
  obtain ⟨safe, supply⟩ := completeSupply keys cap path
  exact ⟨safe.backed.covered, safe.backed.exactReserve, (spendable safe).trans supply⟩

theorem sameHeight (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (left : Branch p xs start n s) (right : Branch p xs start n t) :
    circulating xs s + s.retired = circulating xs t + t.retired :=
  (retainedEquation keys cap left).2.2.trans (retainedEquation keys cap right).2.2.symm

theorem sameLoss (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (left : Branch p xs start n s) (right : Branch p xs start n t)
    (loss : s.retired = t.retired) :
    circulating xs s = circulating xs t := by
  have := sameHeight keys cap left right
  omega

theorem noExcess (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) :
    circulating xs s ≤ totalOf start xs + issued p n ∧
    circulating xs s ≤ totalOf start xs + n * initial p ∧
    circulating xs s < totalOf start xs + 2^128 ∧
    s.retired ≤ totalOf start xs + issued p n := by
  have := (retainedEquation keys cap path).2.2
  have := issuanceWidth p (heightBound path)
  have := issuedBounds p n
  omega

theorem oneBalance (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) {a : Holder} (inside : a ∈ xs) :
    s.accounts a + s.retired ≤ totalOf start xs + issued p n ∧ s.accounts a < 2^256 := by
  have bound := amountWithin keys inside s.accounts
  have eq := (retainedEquation keys cap path).2.2
  have := noOverflow cap path
  unfold circulating at eq
  omega

theorem noDoubleCount (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) :
    (Escrow.keys s.slots).Nodup ∧
    ∀ i ∈ s.slots, Escrow.Valid i.slot := by
  have h := (completeSupply keys cap path).1.backed
  exact ⟨h.unique, h.valid⟩

end Ghost.Supply

#print axioms Ghost.Supply.retainedEquation
#print axioms Ghost.Supply.sameHeight
#print axioms Ghost.Supply.sameLoss
#print axioms Ghost.Supply.noExcess
#print axioms Ghost.Supply.oneBalance
#print axioms Ghost.Supply.noDoubleCount
