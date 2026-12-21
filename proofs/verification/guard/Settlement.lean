import Native
import History

namespace Ghost.Guard

open Ghost.Escrow

/-- Native correspondence assumptions are one-way. A denial can have
other causes, including balances, reserved destinations, and gas. -/
structure ReleaseReads (w : World) (s : Slot) : Prop where
  clocks : height w = s.height ∧ openedAt w = s.time
  owner : instr w = s.instruction
  value : remaining w = s.remaining
  allowed : w.accept (payMessage w) = true → enabled s (.pay (remaining w))

def afterDebit (s : Slot) (fee : Nat) := step s (.debit s.nonce s.remaining fee)

structure ActionReads (w : World) (s : Slot) (marker fee : Nat) : Prop where
  live : enabled s (.debit s.nonce s.remaining fee)
  identity : actionMarker w = marker
  charge : debit w = fee
  value : balance w = (afterDebit s fee).remaining
  allowed : w.accept (recommitMessage w) = true →
    enabled (afterDebit s fee) (.recommit (balance w))

variable {s u : Slot} {w : World} {marker fee : Nat}

theorem retainedRelease (v : Valid s) (link : ReleaseReads w s)
    (ok : run w = some (paid w)) :
    let result := step s (.pay (remaining w))
    s.height + 8640 ≤ w.number ∧ s.time + 259200 ≤ w.timestamp ∧
    arg (payMessage w) 1 = some s.instruction ∧
    arg (payMessage w) 2 = some s.remaining ∧
    result.paid = s.paid + s.remaining ∧ result.recommitted = s.recommitted ∧
    result.active = false ∧ Valid result := by
  have pay := link.allowed ((paysIff w).mp ok).2.2.2.2.2
  obtain ⟨h, t, _⟩ := bothFloors ok
  rw [link.clocks.1] at h
  rw [link.clocks.2] at t
  obtain ⟨_, _, _, dst, val⟩ := payDestination w
  rw [link.owner] at dst
  rw [link.value] at val
  have got := (effects pay).paid
  simp only [Request.payout, link.value] at got
  refine ⟨h, t, dst, val, ?_, ?_, (stateAfter v pay).mpr link.value, preserved v pay⟩
  · rw [link.value]
    exact got
  · simpa [Request.returned] using (effects pay).recommitted

theorem debitExact (link : ActionReads w s marker fee) :
    balance w + debit w = s.remaining := by
  rw [link.value, link.charge]
  exact (effects link.live).remaining

theorem noEmptyRecommit (link : ActionReads w s marker fee)
    (all : fee = s.remaining) : run w ≠ some (recommitted w) := by
  intro ok
  have pay := link.allowed ((recommitsIff w).mp ok).2.2.2.2.2.2
  have eq := debitExact link
  have pos : 1 ≤ balance w := pay.2.2
  rw [link.charge] at eq
  omega

theorem retainedCancel (v : Valid s) (link : ActionReads w s marker fee)
    (ok : run w = some (recommitted w)) :
    let result := step (afterDebit s fee) (.recommit (balance w))
    arg (recommitMessage w) 0 = some marker ∧
    arg (recommitMessage w) 3 = some (s.remaining - fee) ∧
    result.paid = s.paid ∧ result.debits = s.debits + fee ∧
    result.recommitted = s.recommitted + (s.remaining - fee) ∧
    result.active = false ∧ Valid result := by
  have pay := link.allowed ((recommitsIff w).mp ok).2.2.2.2.2.2
  have exactAmount := debitExact link
  rw [link.charge] at exactAmount
  have sub : balance w = s.remaining - fee := by omega
  obtain ⟨_, _, id, _, _, amount, _⟩ := recommitDestination w
  rw [link.identity] at id
  rw [sub] at amount
  have post := preserved v link.live
  refine ⟨id, amount, ?_, ?_, ?_, (stateAfter post pay).mpr link.value, preserved post pay⟩
  · rw [(effects pay).paid]
    simp [afterDebit, (effects link.live).paid, Request.payout]
  · rw [(effects pay).debits]
    simp [afterDebit, (effects link.live).debits, Request.charge]
  · rw [(effects pay).recommitted]
    simp [afterDebit, (effects link.live).recommitted, Request.returned, sub]

end Ghost.Guard

#print axioms Ghost.Guard.retainedRelease
#print axioms Ghost.Guard.debitExact
#print axioms Ghost.Guard.noEmptyRecommit
#print axioms Ghost.Guard.retainedCancel
