import RestoreShoup
import RestoreSwitch

namespace Ghost.PIR

-- The forward and inverse single-pair updates in the pinned ring code.
def scaled (a w : Nat) := mulShoup a w (shoup w)
def forward (a b w : Nat) := (addMod a (scaled b w),subMod a (scaled b w))
def backward (a b w : Nat) := (addMod a b,scaled (subMod a b) w)

variable {a b w x : Nat}

theorem exactScale (aa : a < q) (ww : w < q) :
    scaled a w = a*w%q ∧ scaled a w < q :=
  (exactShoup (Nat.lt_trans aa qFits) ww).2.2

theorem forwardStep (aa : a < q) (bb : b < q) (ww : w < q) :
    forward a b w = ((a + b*w%q)%q,(a+q-b*w%q)%q) ∧
    (forward a b w).1 < q ∧ (forward a b w).2 < q := by
  have scaledB := exactScale bb ww
  have add := (exactAddition aa scaledB.2).2
  have sub := (exactSubtraction aa scaledB.2).2
  refine ⟨?_,add.2,sub.2⟩
  unfold forward
  rw [add.1,sub.1,scaledB.1]

theorem backwardStep (aa : a < q) (bb : b < q) (ww : w < q) :
    backward a b w = ((a+b)%q,((a+q-b)%q)*w%q) ∧
    (backward a b w).1 < q ∧ (backward a b w).2 < q := by
  have sum := (exactAddition aa bb).2
  have diff := (exactSubtraction aa bb).2
  have prod := exactScale diff.2 ww
  refine ⟨?_,sum.2,prod.2⟩
  unfold backward
  rw [sum.1,prod.1,diff.1]

theorem scaledOutput (aa : a < q) (ww : w < q) :
    validDiv (roundedInput (scaled a w)) ∧
    switchModulus (scaled a w) = round (a*w%q) % response ∧
    switchModulus (scaled a w) < 2^32 := by
  have eq := exactScale aa ww
  have result := roundedResult eq.2
  refine ⟨safeRound eq.2,?_,Nat.lt_trans result.2 responseFits.1⟩
  rw [result.1,eq.1]

theorem nearestUnique {other : Nat}
    (below : other*q ≤ x*response + q/2) (above : x*response ≤ other*q + q/2) :
    other = round x := by
  have near := nearest x
  unfold q at *
  omega

theorem onlyWrap (small : x < q) :
    switchModulus x = if round x = response then 0 else round x := by
  rw [(roundedResult small).1]
  have bound := roundBound small
  split
  · rename_i last; rw [last,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem orderedBeforeMask {y : Nat} (order : x ≤ y) : round x ≤ round y := by
  unfold round
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right response order) _)

end Ghost.PIR

#print axioms Ghost.PIR.exactScale
#print axioms Ghost.PIR.forwardStep
#print axioms Ghost.PIR.backwardStep
#print axioms Ghost.PIR.scaledOutput
#print axioms Ghost.PIR.nearestUnique
#print axioms Ghost.PIR.onlyWrap
#print axioms Ghost.PIR.orderedBeforeMask
