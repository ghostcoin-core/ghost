import Invariant

namespace Ghost.Escrow

def Request.payout : Request → Nat
  | .pay x => x
  | _ => 0

def Request.returned : Request → Nat
  | .recommit x => x
  | _ => 0

def Request.charge : Request → Nat
  | .debit _ _ x => x
  | _ => 0

def Request.lost (s : Slot) : Request → Nat
  | .close => s.remaining
  | _ => 0

def Request.inc : Request → Nat
  | .debit .. => 1
  | _ => 0

structure Delta (s : Slot) (r : Request) (u : Slot) : Prop where
  locked : u.locked = s.locked
  policy : u.policy = s.policy
  height : u.height = s.height
  time : u.time = s.time
  remaining : u.remaining + r.amount s = s.remaining
  paid : u.paid = s.paid + r.payout
  recommitted : u.recommitted = s.recommitted + r.returned
  debits : u.debits = s.debits + r.charge
  forfeited : u.forfeited = s.forfeited + Request.lost s r
  nonce : u.nonce = s.nonce + r.inc

variable {s u : Slot} {r : Request}

theorem requestSplit (s r) :
    Request.amount r s = r.payout + r.returned + r.charge + Request.lost s r := by
  cases r <;> simp [Request.amount,Request.payout,Request.returned,Request.charge,Request.lost]

theorem effects (e : enabled s r) : Delta s r (step s r) := by
  have bound := e.2.1
  unfold step settle
  split <;> cases r <;> constructor <;>
    simp only [move,Request.amount,Request.payout,Request.returned,Request.charge,
      Request.lost,Request.inc,Nat.add_zero,Nat.zero_add] at bound ⊢ <;> omega

theorem stateAfter (v : Valid s) (e : enabled s r) :
    (step s r).active = false ↔ r.amount s = s.remaining := by
  rw [(preserved v e).live,decide_eq_false_iff_not]
  have b := (effects e).remaining
  omega

theorem exhausted (v : Valid s) (e : enabled s r) (all : r.amount s = s.remaining) :
    Cleared (step s r) ∧ ∀ later, ¬enabled (step s r) later := by
  have off := (stateAfter v e).mpr all
  exact ⟨(preserved v e).closed off,closedNoAction off⟩

theorem staleDebit {n exp x} (e : enabled s (.debit n exp x)) :
    n = s.nonce ∧ exp = s.remaining ∧ s.nonce + 1 < nonceBound := by
  have hi : s.nonce < nonceBound - 1 := e.2.2.2.2.2
  exact ⟨e.2.2.2.1,e.2.2.2.2.1,by omega⟩

theorem nonceCeiling (hi : s.nonce = nonceBound-1) (n expected x : Nat) :
    ¬enabled s (.debit n expected x) := by
  intro e
  have lt := (staleDebit e).2.2
  omega

-- Zero-debit actions can still consume a nonce when the base fee is
-- zero. The EVM may not keep the effects of a failed nested call.
theorem zeroDebit (v : Valid s) (live : s.active = true)
    (room : s.nonce+1 < nonceBound) :
    let r := Request.debit s.nonce s.remaining 0
    enabled s r ∧ (step s r).nonce = s.nonce+1 ∧
    (step s r).remaining = s.remaining ∧ (step s r).active = true := by
  let r := Request.debit s.nonce s.remaining 0
  have ok : enabled s r :=
    ⟨live,Nat.zero_le _,Nat.zero_le _,rfl,rfl,show s.nonce < nonceBound-1 by omega⟩
  have facts := effects ok
  have value : (step s r).remaining = s.remaining := facts.remaining
  refine ⟨ok,facts.nonce,value,?_⟩
  change (step s r).active = _
  rw [(preserved v ok).live,value,← v.live,live]

end Ghost.Escrow

#print axioms Ghost.Escrow.requestSplit
#print axioms Ghost.Escrow.effects
#print axioms Ghost.Escrow.stateAfter
#print axioms Ghost.Escrow.exhausted
#print axioms Ghost.Escrow.staleDebit
#print axioms Ghost.Escrow.nonceCeiling
#print axioms Ghost.Escrow.zeroDebit
