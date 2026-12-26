import TotalEscrow

namespace Ghost.TotalWords

open Ghost.Escrow (Book Slot Request)

def policySteps (s : Slot) : List Request → List Posting
  | [] => []
  | r :: rs => request s r ++ policySteps (Escrow.step s r) rs

theorem policyExecution {s u : Slot} {b c : Book} {rs : List Request}
    (fits : b.fits) (h : Escrow.Ledger s b rs u c) :
    ledger b (policySteps s rs) = some c := by
  induction h with
  | done => rfl
  | @more s b r rs u c ok enough room later ih =>
    have next : (Escrow.post b s r).fits :=
      ⟨room, fits.2.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fits.2.2⟩
    rw [policySteps, ledgerAppend, posted b s r enough fits.2.2 room]
    exact ih next

theorem policyStorage (a : Store) {s u : Slot} {b : Book} {rs : List Request}
    (h : Escrow.Ledger s (book a) rs u b) :
    ∃ t, execute a (policySteps s rs) = some t ∧ book t = b :=
  (success _ _ _).mp (policyExecution (bookFits a) h)

theorem policyReconciled (a t : Store) {s u : Slot} {b : Book} {rs : List Request}
    (ok : Escrow.Valid s) (h : Escrow.Ledger s (book a) rs u b)
    (kept : execute a (policySteps s rs) = some t) :
    value (held t) + (rs.map Request.payout).sum + (rs.map Request.returned).sum +
      (rs.map Request.charge).sum + (u.forfeited - s.forfeited) = value (held a) := by
  obtain ⟨dest, done, eq⟩ := policyStorage a h
  rw [kept] at done
  cases done
  rw [(totalsExact t).2.2, (totalsExact a).2.2, eq]
  exact Escrow.reconciled ok h

theorem policyAndOpening (a : Store) (s : Slot) {u : Slot} {b : Book} {rs : List Request}
    (covered : (book a).outgoing + s.locked ≤ (book a).incoming)
    (room : (book a).held + s.locked < limit)
    (h : Escrow.Ledger (Escrow.initial s) (Escrow.enter (book a) s) rs u b) :
    ∃ t, execute a (opening s.locked ++ policySteps (Escrow.initial s) rs) = some t ∧
      book t = b := by
  have fit := bookFits a
  have post : (Escrow.enter (book a) s).fits :=
    ⟨fit.1, Nat.lt_of_le_of_lt covered fit.1, room⟩
  apply (success _ _ _).mp
  rw [ledgerAppend, locked (book a) s covered fit.1 room]
  exact policyExecution post h

theorem policyNoCreation (a : Store) (s : Slot) {u : Slot} {b : Book} {rs : List Request}
    (valid : Escrow.Valid (Escrow.initial s))
    (covered : (book a).outgoing + s.locked ≤ (book a).incoming)
    (room : (book a).held + s.locked < limit)
    (h : Escrow.Ledger (Escrow.initial s) (Escrow.enter (book a) s) rs u b) :
    ∃ t x y, execute a (opening s.locked ++ policySteps (Escrow.initial s) rs) = some t ∧
      hidden a = some x ∧ hidden t = some y ∧
      value y + value (held t) + u.paid + u.debits + u.forfeited =
        value x + value (held a) := by
  obtain ⟨t, done, eq⟩ := policyAndOpening a s covered room h
  obtain ⟨ok, balance⟩ := Escrow.noCreation covered valid h
  obtain ⟨x, before, hx⟩ := hiddenCovered a (by omega)
  obtain ⟨y, after, hy⟩ := hiddenCovered t (by rw [eq]; exact ok)
  refine ⟨t, x, y, done, before, after, ?_⟩
  rw [(totalsExact t).2.2, (totalsExact a).2.2, eq]
  rw [eq] at hy
  omega

#print axioms policyExecution
#print axioms policyStorage
#print axioms policyReconciled
#print axioms policyAndOpening
#print axioms policyNoCreation

end Ghost.TotalWords
