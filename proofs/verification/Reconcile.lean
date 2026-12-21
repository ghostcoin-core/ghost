import Solvent

namespace Ghost.Opening
open Journal

structure Operation where
  call : Call
  terms : Terms

def Operation.ready (a : Operation) (f : Frame Notice) (xs : List Holder) :=
  (a.call.execute f).2 = true →
    Posted a.terms a.call (funds f) a.call.request.program ∧
    match a.call.request with
    | .deposit k _ => CanLock (funds f) xs a.terms k
    | .spend u => CanPay (funds f) xs a.terms u

def reconcile (m : Money) (o : Terms) : Request → Money
  | .deposit k _ => m.locked o k
  | .spend u => m.paid o u

def retiredBy (o : Terms) : Request → Nat
  | .deposit .. => 0
  | .spend u => o.removed u

def Operation.removed (a : Operation) (f : Frame Notice) :=
  if (a.call.execute f).2 then retiredBy a.terms a.call.request else 0

theorem admissionProof {K c w f u} (check : Call.Checked K w c)
    (active : (c.execute f).2 = true) (request : c.request = .spend u) : Verified K u := by
  apply check.2 u request
  rw [callOutcome] at active
  simp only [Call.succeeds,Bool.and_eq_true] at active
  exact active.1.1.1

theorem oneLedger {K w f xs a r} (ok : Call.Checked K w (Operation.call a))
    (h : Backed (funds f) xs r) (agrees : a.ready f xs)
    (accepted : (a.call.execute f).2 = true) :
    funds (a.call.execute f).1 = reconcile (funds f) a.terms a.call.request ∧
    Changes K ((funds f).book xs r)
      ((funds (a.call.execute f).1).book xs (r + a.removed f)) := by
  obtain ⟨trace,guard⟩ := agrees accepted
  rw [posted trace accepted]
  simp only [Operation.removed,accepted,ite_true]
  cases choice : a.call.request with
  | deposit k leaf =>
    rw [choice] at guard
    have done := depositSafe h (show CanLock _ _ _ _ from guard) leaf
    rw [done.1]
    exact ⟨rfl,Changes.deposit done.2⟩
  | spend u =>
    rw [choice] at guard
    have proof := admissionProof ok accepted choice
    have allowed : CanPay (funds f) xs a.terms u := guard
    rw [(paymentSafe h allowed proof).1]
    exact ⟨rfl,Changes.payment proof allowed.fees (paidBook h allowed proof)⟩

def received (o : Terms) (who : Holder) : Request → Nat
  | .deposit .. => 0
  | .spend u =>
    (if who = destination u then u.packet.out else 0) +
    (if who = o.miner then tip u o.reference o.base else 0)

def contributed (o : Terms) (who : Holder) : Request → Nat
  | .deposit k _ => if who = o.sender then o.locked k else 0
  | .spend _ => 0

def Operation.flow (a : Operation) (f : Frame Notice) (which : Terms → Request → Nat) :=
  if (a.call.execute f).2 then which a.terms a.call.request else 0

theorem oneAccount {K w f xs a r} (ok : Call.Checked K w (Operation.call a))
    (h : Backed (funds f) xs r) (agrees : a.ready f xs) (who : Holder) :
    (funds (a.call.execute f).1).accounts who + a.flow f (fun o => contributed o who) =
    (funds f).accounts who + a.flow f (fun o => received o who) := by
  unfold Operation.flow
  cases flag : (a.call.execute f).2 with
  | false => rw [rejectedFunds flag]; rfl
  | true =>
    rw [(oneLedger ok h agrees flag).1]
    have can := (agrees flag).2
    cases choice : a.call.request with
    | spend u =>
      simp only [ite_true,reconcile,received,contributed,paidTwice,Nat.add_zero,Nat.add_assoc]
    | deposit k leaf =>
      rw [choice] at can
      have range : CanLock (funds f) xs a.terms k := can
      by_cases eq : who = a.terms.sender
      · subst who
        simp [reconcile,Money.locked,contributed,debit,updated,received,Nat.sub_add_cancel range.funded]
      · simp [reconcile,Money.locked,contributed,debit,updated,received,eq]

theorem oneStep {K w f xs a r} (ok : Call.Checked K w (Operation.call a))
    (h : Backed (funds f) xs r) (agrees : a.ready f xs) :
    Changes K ((funds f).book xs r)
      ((funds (a.call.execute f).1).book xs (r + a.removed f)) ∧
    Backed (funds (a.call.execute f).1) xs (r + a.removed f) := by
  have change : Changes K ((funds f).book xs r)
      ((funds (a.call.execute f).1).book xs (r + a.removed f)) := by
    cases flag : (a.call.execute f).2 with
    | false =>
      rw [rejectedFunds flag,Operation.removed,flag]
      exact Changes.unchanged _
    | true => exact (oneLedger ok h agrees flag).2
  have step := sharedBalance h.valid change
  exact ⟨change,h.uniq,step.1,step.2.symm ▸ h.small⟩

end Ghost.Opening
#print axioms Ghost.Opening.admissionProof
#print axioms Ghost.Opening.oneLedger
#print axioms Ghost.Opening.oneAccount
#print axioms Ghost.Opening.oneStep
