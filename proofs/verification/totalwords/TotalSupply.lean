import TotalMoves

namespace Ghost.TotalWords

open Ghost.Opening (Holder Wallets totalOf)
open Ghost.Supply Ghost.Emission

variable {xs : List Holder} {start : Wallets} {n : Nat} {s t : State} {p : Profile}

/-- Existence of a sequence of representable helper arguments at each
    retained transition. The branch contains the successful postings,
    not a trace of speculative calls or failed transactions. -/
theorem branchProgram (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Branch p xs start n s) : realizable (book none) s.pool := by
  induction h with
  | origin =>
    rw [initial]
    exact sameBook _
  | append prior _ steps _ ih =>
    have segment := movements (completeSupply keys cap prior).1 steps
    exact joinBooks ih segment

theorem branchStorage (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Branch p xs start n s) :
    ∃ ps a, execute none ps = some a ∧ book a = s.pool := by
  obtain ⟨ps, accepted⟩ := branchProgram keys cap h
  exact ⟨ps, (success none ps s.pool).mp accepted⟩

theorem retainedHidden (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Branch p xs start n s) (a : Store) (eq : book a = s.pool) :
    ∃ v, hidden a = some v ∧ value v + value (totals a).2 = value (totals a).1 ∧
      value (held a) = Escrow.reserve s.slots ∧
      totalOf s.accounts xs + value v + value (held a) + s.retired =
        totalOf start xs + issued p n := by
  obtain ⟨covered, reserve, sheet⟩ := retainedEquation keys cap h
  obtain ⟨v, readout, amount⟩ := hiddenCovered a (by rw [eq]; exact covered)
  refine ⟨v, readout, ?_, ?_, ?_⟩
  · rw [(totalsExact a).1, (totalsExact a).2.1]
    exact amount
  · rw [(totalsExact a).2.2, eq, reserve]
  · rw [(totalsExact a).2.2, eq, reserve]
    rw [eq] at amount
    unfold circulating at sheet
    omega

theorem storageEquation (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Branch p xs start n s) :
    ∃ ps a v, execute none ps = some a ∧ book a = s.pool ∧ hidden a = some v ∧
      value v + value (totals a).2 = value (totals a).1 ∧
      value (held a) = Escrow.reserve s.slots ∧
      totalOf s.accounts xs + value v + value (held a) + s.retired =
        totalOf start xs + issued p n := by
  obtain ⟨ps, a, ran, eq⟩ := branchStorage keys cap h
  obtain ⟨v, rest⟩ := retainedHidden keys cap h a eq
  exact ⟨ps, a, v, ran, eq, rest⟩

theorem sameHeight (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (left : Branch p xs start n s) (right : Branch p xs start n t)
    (a b : Store) (asStored : book a = s.pool) (btStored : book b = t.pool) :
    ∃ v w, hidden a = some v ∧ hidden b = some w ∧
      totalOf s.accounts xs + value v + value (held a) + s.retired =
      totalOf t.accounts xs + value w + value (held b) + t.retired := by
  obtain ⟨v, va, _, _, amountA⟩ := retainedHidden keys cap left a asStored
  obtain ⟨w, wb, _, _, amountB⟩ := retainedHidden keys cap right b btStored
  exact ⟨v,w,va,wb,amountA.trans amountB.symm⟩

#print axioms branchProgram
#print axioms branchStorage
#print axioms retainedHidden
#print axioms storageEquation
#print axioms sameHeight

end Ghost.TotalWords
