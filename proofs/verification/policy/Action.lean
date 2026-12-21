import Storage

namespace Ghost.Escrow

-- The node checks the current nonce and remaining value before settlement.
-- A commitment to the action and the proof verifier are outside this model.
structure Action where
  nonce : Nat
  expected : Nat
  debit : Nat
  burn : Nat
  tip : Nat

def Action.request (a : Action) := Request.debit a.nonce a.expected a.debit

structure Checked (s : Slot) (a : Action) : Prop where
  affordable : enabled s a.request
  covers : a.burn ≤ a.debit
  reward : a.tip = a.debit - a.burn

variable {s u : Slot} {a : Action} {rs : List Request}

theorem feesExact (v : Valid s) (ok : Checked s a) :
    a.burn + a.tip = a.debit ∧ a.burn + a.tip < 2^96 ∧
    a.burn + a.tip + (step s a.request).remaining = s.remaining := by
  have cover := ok.covers
  have tip := ok.reward
  have range : a.debit < 2^96 := (noWrap v ok.affordable).2.1
  have eq : (step s a.request).remaining + a.debit = s.remaining :=
    (effects ok.affordable).remaining
  omega

-- EVM returns normally, EVM call fails and restores its local snapshot,
-- or the surrounding transaction rolls back. The last case has no
-- retained transition even if the speculative call has already run.
inductive Result where
  | returned
  | reverted
  | discarded
  deriving DecidableEq, Repr

def keep (s : Slot) (a : Action) (called : Slot) : Result → Slot
  | .returned => called
  | .reverted => step s a.request
  | .discarded => s

def retained (a : Action) (rs : List Request) : Result → List Request
  | .returned => a.request :: rs
  | .reverted => [a.request]
  | .discarded => []

theorem actionTrace (ok : Checked s a) (calls : Trace (step s a.request) rs u)
    (k : Result) : Trace s (retained a rs k) (keep s a u k) := by
  cases k with
  | returned => exact .more ok.affordable calls
  | reverted => exact .more ok.affordable (.done _)
  | discarded => exact .done _

theorem failedCall (v : Valid s) (ok : Checked s a) (u : Slot) :
    let t := keep s a u .reverted
    t.nonce = a.nonce+1 ∧ t.paid = s.paid ∧ t.recommitted = s.recommitted ∧
    t.forfeited = s.forfeited ∧ t.debits = s.debits + a.debit ∧
    t.remaining + a.burn + a.tip = s.remaining ∧ Valid t := by
  have nonce : a.nonce = s.nonce := (staleDebit ok.affordable).1
  have q := effects ok.affordable
  have fees := (feesExact v ok).2.2
  dsimp only [keep]
  rw [nonce]
  refine ⟨q.nonce,q.paid,q.recommitted,q.forfeited,q.debits,?_,preserved v ok.affordable⟩
  omega

theorem actionReplay (v : Valid s) (ok : Checked s a)
    (calls : Trace (step s a.request) rs u) (k : Result) (kept : k ≠ .discarded)
    (expected amount : Nat) :
    ¬enabled (decode (encode (keep s a u k))) (.debit a.nonce expected amount) := by
  apply replayRefused v (actionTrace ok calls k)
  cases k with
  | returned => exact List.mem_cons_self
  | reverted => exact List.mem_cons_self
  | discarded => contradiction

theorem exhaustedByFee (v : Valid s) (ok : Checked s a) (all : a.debit = s.remaining)
    (calls : Trace (step s a.request) rs u) : rs = [] ∧ u = step s a.request := by
  exact staysClosed ((stateAfter v ok.affordable).mpr all) calls

theorem discardedAction (ok : Checked s a) (u : Slot) :
    keep s a u .discarded = s ∧ enabled (keep s a u .discarded) a.request :=
  ⟨rfl,ok.affordable⟩

end Ghost.Escrow

#print axioms Ghost.Escrow.feesExact
#print axioms Ghost.Escrow.actionTrace
#print axioms Ghost.Escrow.failedCall
#print axioms Ghost.Escrow.actionReplay
#print axioms Ghost.Escrow.exhaustedByFee
#print axioms Ghost.Escrow.discardedAction
