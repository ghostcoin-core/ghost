import TotalGoLedger

namespace Ghost.TotalWords

open Ghost.Escrow (Slot Request Book Valid)
open Ghost.CodeProofs.Go

/-- The amount-only part of opening and the four Go helpers. A reveal fee
    is accounted separately. The caller checks the debit arguments. -/
def accepted (a : Store) (s : Slot) (rs : List Request) (g : GoEscrowSlot) (t : Store) : Prop :=
  go_OpenEscrowSlot s.locked = .ok (fields (Escrow.initial s)) ∧
  guards (Escrow.initial s) rs ∧
  runEscrowTrace (fields (Escrow.initial s)) (rs.map kind) = .ok g ∧
  execute a (opening s.locked ++ policySteps (Escrow.initial s) rs) = some t

theorem validOpen (a : Store) (s : Slot) (rs : List Request) (g : GoEscrowSlot)
    (t : Store) (fit : Escrow.Fits s) (done : accepted a s rs g t) :
    Valid (Escrow.initial s) :=
  Escrow.opened ((slotStart s).mp done.1) fit

theorem openLedger (a : Store) (s : Slot) (rs : List Request) (g : GoEscrowSlot) (t : Store)
    (fit : Escrow.Fits s) (ok : (book a).outgoing + s.locked ≤ (book a).incoming)
    (done : accepted a s rs g t) :
    (book a).held + s.locked < limit ∧
    ∃ u, Escrow.Ledger (Escrow.initial s) (Escrow.enter (book a) s) rs u (book t) ∧
      fields u = g := by
  have v := validOpen _ _ _ _ _ fit done
  obtain ⟨_,now,run,disk⟩ := done
  obtain ⟨u,trace,eq⟩ := (fieldsTrace _ v _ _).mp ⟨now,run⟩
  have numbers := (success a _ (book t)).mpr ⟨t,disk,rfl⟩
  rw [ledgerAppend] at numbers
  have width : s.locked < limit := Nat.lt_trans v.amount.2 (by decide : Escrow.amountBound < limit)
  have enough : ledger (book a) (opening s.locked) ≠ none := by
    intro stop
    simp [stop] at numbers
  have bound := (openIff (book a) s.locked width).mp enough
  have fits : (Escrow.enter (book a) s).fits := ⟨(bookFits a).1,bound.1,bound.2⟩
  rw [locked (book a) s ok (bookFits a).1 bound.2] at numbers
  exact ⟨bound.2,u,tracePosted v fits trace numbers,eq⟩

theorem acceptedBalance (a : Store) (s : Slot) (rs : List Request) (g : GoEscrowSlot) (t : Store)
    (fit : Escrow.Fits s) (ok : (book a).outgoing + s.locked ≤ (book a).incoming)
    (done : accepted a s rs g t) :
    ∃ before after, hidden a = some before ∧ hidden t = some after ∧
      value after + value (held t) + g.paid + g.actionDebits + g.forfeited =
      value before + value (held a) := by
  obtain ⟨room,u,h,rfl⟩ := openLedger _ _ _ _ _ fit ok done
  obtain ⟨x,before,after,disk,prior,later,eq⟩ :=
    policyNoCreation a s (validOpen _ _ _ _ _ fit done) ok room h
  rw [done.2.2.2] at disk
  cases disk
  exact ⟨before,after,prior,later,eq⟩

theorem acceptedAccounting (a : Store) (s : Slot) (rs : List Request) (g : GoEscrowSlot) (t : Store)
    (fit : Escrow.Fits s)
    (done : accepted a s rs g t) :
    go_EscrowSlot_Balanced g = true ∧ g.out = s.locked ∧ g.remaining ≤ s.locked :=
  go_EscrowSlot_trace_invariant _ (fieldsBalanced _ (validOpen a s rs g t fit done)) done.2.2.1

theorem ledgerAccepted (a : Store) (s u : Slot) (rs : List Request) (c : Book)
    (range : 0 < s.locked ∧ s.locked < Escrow.amountBound)
    (fit : Escrow.Fits s) (ok : (book a).outgoing + s.locked ≤ (book a).incoming)
    (room : (book a).held + s.locked < limit)
    (h : Escrow.Ledger (Escrow.initial s) (Escrow.enter (book a) s) rs u c) :
    ∃ t, accepted a s rs (fields u) t ∧ book t = c := by
  obtain ⟨t,disk,eq⟩ := policyAndOpening a s ok room h
  obtain ⟨now,run⟩ := (fieldsTrace _ (Escrow.opened range fit) _ _).mpr ⟨u,Escrow.follows h,rfl⟩
  exact ⟨t,⟨(slotStart s).mpr range,now,run,disk⟩,eq⟩

theorem noOverpay (a : Store) (s : Slot) (rs : List Request) (g : GoEscrowSlot) (t : Store)
    (fit : Escrow.Fits s) (done : accepted a s rs g t) :
    g.paid + g.actionDebits + g.recommitted + g.forfeited ≤ s.locked := by
  obtain ⟨bal,out,_⟩ := acceptedAccounting a s rs g t fit done
  have sum := ((go_EscrowSlot_Balanced_iff g).mp bal).1
  omega

#print axioms validOpen
#print axioms openLedger
#print axioms acceptedBalance
#print axioms acceptedAccounting
#print axioms ledgerAccepted
#print axioms noOverpay

end Ghost.TotalWords
