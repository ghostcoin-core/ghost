import EmptyPolicy

namespace Ghost.Variants

variable {l : Layout} {p : Word} {t : Trace}

def Balanced (l : Layout) (p : Word) (t : Trace) : Prop :=
  amount (hidden t l.inputAt) < 2^96 ∧ amount (published p l.payout) < 2^96 ∧
  amount (hidden t l.changeAt) < 2^96 ∧ amount (published p l.fee) < 2^96 ∧
  amount (hidden t l.inputAt) = amount (published p l.payout) +
    amount (hidden t l.changeAt) + amount (published p l.fee)

theorem reconcile (ok : Placed l) (agree : Aligned l) (h : Projected l p t) :
    Balanced l p t := by
  have eq := conservation (normalize ok agree h)
  obtain ⟨a,b⟩ := publicWords p ok
  rw [privateWord, privateWord, a, b] at eq
  exact eq

theorem legacyMoney (h : Projected legacy p t) : Balanced legacy p t :=
  reconcile positions.2.1 legacyAligned h

theorem ordinaryMoney (h : Projected ordinary p t) : Balanced ordinary p t :=
  reconcile positions.1 ordinaryAligned h

theorem scaleMoney (h : Projected scale p t) : Balanced scale p t :=
  reconcile positions.2.2.2 scaleAligned h

theorem policyMoney (h : Projected policy p t) : Balanced policy p t :=
  reconcile positions.2.2.1 policyAligned h

theorem noHiddenChange (h : Projected policy p t) :
    amount (hidden t 960) = 0 ∧
    amount (hidden t 96) = amount (published p 143) + amount (published p 175) ∧
    amount (published p 143) + amount (published p 175) < 2^96 := by
  have just := policyEmpty h
  have balance := policyMoney h
  unfold Balanced at balance
  have split := balance.2.2.2.2
  rw [just, Nat.add_zero] at split
  exact ⟨just, split, split ▸ balance.1⟩

theorem feeBound (eq : Balanced l p t) :
    amount (published p l.payout) + amount (published p l.fee) ≤
      amount (hidden t l.inputAt) := by
  unfold Balanced at eq
  omega

theorem tight (eq : Balanced l p t)
    (bound : amount (hidden t l.inputAt) = amount (published p l.fee)) :
    amount (published p l.payout) = 0 ∧ amount (hidden t l.changeAt) = 0 := by
  unfold Balanced at eq
  omega

theorem residual (eq : Balanced l p t) :
    amount (hidden t l.changeAt) =
      amount (hidden t l.inputAt) - amount (published p l.payout) - amount (published p l.fee) := by
  unfold Balanced at eq
  omega

end Ghost.Variants

#print axioms Ghost.Variants.reconcile
#print axioms Ghost.Variants.legacyMoney
#print axioms Ghost.Variants.ordinaryMoney
#print axioms Ghost.Variants.scaleMoney
#print axioms Ghost.Variants.policyMoney
#print axioms Ghost.Variants.noHiddenChange
#print axioms Ghost.Variants.feeBound
#print axioms Ghost.Variants.tight
#print axioms Ghost.Variants.residual
