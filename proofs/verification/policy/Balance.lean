import Storage

namespace Ghost.Escrow

-- The balance accessor reads the high twelve bytes of the second word.
-- It is used for a return value, never to decide whether a slot exists.
def remainingWord (word : Nat) : Nat := (word / 2^160) % 2^96

def fullRead (w : Words) : Nat :=
  if w.w0 = 0 ∧ w.w1 = 0 ∧ w.w2 = 0 ∧ w.w3 = 0 then 0
  else (decode w).remaining

-- The absent branch is significant even for arbitrary storage, independent
-- of the metadata fields and without assuming that the balance is positive.
theorem sameBalance (w : Words) : remainingWord w.w1 = fullRead w := by
  unfold fullRead
  split
  next absent => rw [absent.2.1]; rfl
  next => rfl

theorem balanceAfter {s u : Slot} {rs : List Request} (v : Valid s) (h : Trace s rs u) :
    s.remaining = remainingWord (encode u).w1 + (rs.map Request.payout).sum +
      (rs.map Request.returned).sum + (rs.map Request.charge).sum +
      (u.forfeited - s.forfeited) := by
  change s.remaining = (decode (encode u)).remaining + _ + _ + _ + _
  rw [readBack (survives v h)]
  exact completeHistory v h

end Ghost.Escrow

#print axioms Ghost.Escrow.sameBalance
#print axioms Ghost.Escrow.balanceAfter
