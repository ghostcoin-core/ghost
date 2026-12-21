import ProfileBalance

namespace Ghost.Variants

inductive Kind where
  | old
  | current
  | packed
  | escrow

def Kind.layout : Kind → Layout
  | .old => legacy
  | .current => ordinary
  | .packed => scale
  | .escrow => policy

theorem anyMoney {k : Kind} {p : Word} {t : Trace} (h : Projected k.layout p t) :
    Balanced k.layout p t := by
  cases k
  · exact legacyMoney h
  · exact ordinaryMoney h
  · exact scaleMoney h
  · exact policyMoney h

/-- One line of descent. Authentication of the connection between traces
is separate. Only the change amount can feed the next spend in this list.
The payout of an escrow step is value locked for that policy. -/
inductive Trail : Nat → Nat → Nat → Nat → Prop
  | stop (x) : Trail x 0 0 x
  | add {k : Kind} {p t paid fees left} (h : Projected k.layout p t)
      (tail : Trail (amount (hidden t k.layout.changeAt)) paid fees left) :
    Trail (amount (hidden t k.layout.inputAt))
      (amount (published p k.layout.payout) + paid) (amount (published p k.layout.fee) + fees) left

variable {x paid fees left : Nat}

theorem wholeTrail (path : Trail x paid fees left) : x = paid + fees + left := by
  induction path with
  | stop => omega
  | add h _ ih =>
    have := (anyMoney h).2.2.2.2
    omega

theorem noNewValue (path : Trail x paid fees left) :
    paid + fees ≤ x ∧ left ≤ x ∧ (left = x ↔ paid = 0 ∧ fees = 0) := by
  have := wholeTrail path
  omega

theorem afterPolicy {p t} (h : Projected policy p t)
    (tail : Trail (amount (hidden t policy.changeAt)) paid fees left) :
    paid = 0 ∧ fees = 0 ∧ left = 0 := by
  have := wholeTrail tail
  rw [policyEmpty h] at this
  omega

theorem afterAllFees {k : Kind} {p t} (h : Projected k.layout p t)
    (atLimit : amount (hidden t k.layout.inputAt) = amount (published p k.layout.fee))
    (tail : Trail (amount (hidden t k.layout.changeAt)) paid fees left) :
    amount (published p k.layout.payout) = 0 ∧ paid = 0 ∧ fees = 0 ∧ left = 0 := by
  obtain ⟨out,change⟩ := tight (anyMoney h) atLimit
  have := wholeTrail tail
  rw [change] at this
  omega

theorem cannotAffordMore {k : Kind} {p t} (h : Projected k.layout p t)
    (tail : Trail (amount (hidden t k.layout.changeAt)) paid fees left) :
    amount (published p k.layout.payout) + paid + amount (published p k.layout.fee) + fees < 2^96 := by
  have := wholeTrail tail
  have eq := anyMoney h
  unfold Balanced at eq
  omega

end Ghost.Variants

#print axioms Ghost.Variants.anyMoney
#print axioms Ghost.Variants.wholeTrail
#print axioms Ghost.Variants.noNewValue
#print axioms Ghost.Variants.afterPolicy
#print axioms Ghost.Variants.afterAllFees
#print axioms Ghost.Variants.cannotAffordMore
