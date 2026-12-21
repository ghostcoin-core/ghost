import Transition

namespace Ghost.Escrow

-- One slot and one retained branch. Only successful transitions are
-- listed. The action and journal lemmas below determine which survive.
inductive Trace : Slot → List Request → Slot → Prop
  | done (s) : Trace s [] s
  | more {s r rs u} (ok : enabled s r) (tail : Trace (step s r) rs u) :
    Trace s (r :: rs) u

def sequence : List Request → List Nat
  | [] => []
  | .debit nonce _ _ :: rest => nonce :: sequence rest
  | _ :: rest => sequence rest

variable {s u z : Slot} {rs rest : List Request}

theorem concatenate (early : Trace s rs u) (late : Trace u rest z) :
    Trace s (rs ++ rest) z := by
  induction early with
  | done => exact late
  | more ok _ ih => exact .more ok (ih late)

theorem survives (v : Valid s) (h : Trace s rs u) : Valid u := by
  induction h with
  | done => exact v
  | more ok _ ih => exact ih (preserved v ok)

theorem unchangedOwner (h : Trace s rs u) :
    u.policy = s.policy ∧ u.height = s.height ∧ u.time = s.time ∧ u.locked = s.locked := by
  induction h with
  | done => simp
  | more ok _ ih =>
    have q := effects ok
    exact ⟨ih.1.trans q.policy,ih.2.1.trans q.height,ih.2.2.1.trans q.time,ih.2.2.2.trans q.locked⟩

theorem measured (h : Trace s rs u) :
    u.paid = s.paid + (rs.map Request.payout).sum ∧
    u.recommitted = s.recommitted + (rs.map Request.returned).sum ∧
    u.debits = s.debits + (rs.map Request.charge).sum ∧
    u.forfeited ≥ s.forfeited ∧ u.remaining ≤ s.remaining := by
  induction h with
  | done => simp
  | @more s r rs u ok _ ih =>
    have q := effects ok
    obtain ⟨p,c,d,f,left⟩ := ih
    rw [q.paid] at p
    rw [q.recommitted] at c
    rw [q.debits] at d
    rw [q.forfeited] at f
    have rem := q.remaining
    simp only [List.map_cons,List.sum_cons]
    omega

theorem completeHistory (v : Valid s) (h : Trace s rs u) :
    s.remaining = u.remaining + (rs.map Request.payout).sum +
      (rs.map Request.returned).sum + (rs.map Request.charge).sum +
      (u.forfeited - s.forfeited) := by
  have a := v.balance
  have b := (survives v h).balance
  have eq := (unchangedOwner h).2.2.2
  obtain ⟨p,c,d,f,_⟩ := measured h
  unfold Balanced at a b
  omega

theorem noOverdraw (v : Valid s) (h : Trace s rs u) :
    (rs.map Request.payout).sum + (rs.map Request.returned).sum +
      (rs.map Request.charge).sum ≤ s.remaining := by
  have eq := completeHistory v h
  omega

theorem staysClosed (off : s.active = false) (h : Trace s rs u) : rs = [] ∧ u = s := by
  cases h with
  | done => exact ⟨rfl,rfl⟩
  | more ok => exact (closedNoAction off _ ok).elim

theorem increments (h : Trace s rs u) : u.nonce = s.nonce + (sequence rs).length := by
  induction h with
  | done => rfl
  | @more s r rs u ok _ ih =>
    rw [ih,(effects ok).nonce]
    cases r <;> simp only [sequence, Request.inc, List.length_cons] <;> omega

theorem nonceRange (h : Trace s rs u) {n} (used : n ∈ sequence rs) :
    s.nonce ≤ n ∧ n < u.nonce := by
  induction h with
  | done => contradiction
  | @more s r rs u ok tail ih =>
    have count := increments tail
    have inc := (effects ok).nonce
    cases r with
    | debit k expected x =>
      have current := (staleDebit ok).1
      rcases List.mem_cons.mp used with eq | later
      · simp only [Request.inc] at inc
        omega
      · have next := ih later
        simp only [Request.inc] at inc
        omega
    | _ =>
      have next := ih used
      simp only [Request.inc] at inc
      omega

theorem noncesUnique (h : Trace s rs u) : (sequence rs).Nodup := by
  induction h with
  | done => exact List.nodup_nil
  | @more s r rs u ok tail ih =>
    cases r with
    | debit k expected x =>
      refine List.nodup_cons.mpr ⟨?_,ih⟩
      intro used
      have later := (nonceRange tail used).1
      have current := (staleDebit ok).1
      have inc := (effects ok).nonce
      simp only [Request.inc] at inc
      omega
    | _ => exact ih

theorem alreadyCharged (h : Trace s rs u) {n} (used : n ∈ sequence rs)
    (expected x : Nat) : ¬enabled u (.debit n expected x) := by
  intro ok
  exact Nat.ne_of_lt (nonceRange h used).2 (staleDebit ok).1

end Ghost.Escrow

#print axioms Ghost.Escrow.concatenate
#print axioms Ghost.Escrow.survives
#print axioms Ghost.Escrow.unchangedOwner
#print axioms Ghost.Escrow.measured
#print axioms Ghost.Escrow.completeHistory
#print axioms Ghost.Escrow.noOverdraw
#print axioms Ghost.Escrow.staysClosed
#print axioms Ghost.Escrow.increments
#print axioms Ghost.Escrow.nonceRange
#print axioms Ghost.Escrow.noncesUnique
#print axioms Ghost.Escrow.alreadyCharged
