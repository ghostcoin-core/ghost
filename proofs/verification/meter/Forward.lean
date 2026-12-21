import NativeCosts

namespace Ghost.Meter

/-- After overhead, the parent retains one sixty-fourth. -/
def cap (ready : Nat) := ready - ready/64

def forward (ready request : Nat) := min request (cap ready)

def required (charge : Nat) := charge + (charge-1)/63

theorem exactCap (budget charge : Nat) :
    charge ≤ cap budget ↔ required charge ≤ budget := by
  unfold cap required
  omega

theorem exactCall (budget charge request : Nat) :
    charge ≤ forward budget request ↔ charge ≤ request ∧ required charge ≤ budget := by
  unfold forward
  rw [Nat.le_min,exactCap]

theorem ceiling (budget request : Nat) :
    forward budget request ≤ budget ∧ forward budget request ≤ request := by
  unfold forward cap
  omega

theorem maximum (budget request : Nat) (all : budget ≤ request) :
    forward budget request = cap budget := by unfold forward cap; omega

theorem oneMore (budget : Nat) :
    cap budget ≤ cap (budget+1) ∧ cap (budget+1) ≤ cap budget + 1 := by
  unfold cap
  omega

theorem tight (charge : Nat) : cap (required charge) = charge := by
  unfold required cap
  omega

theorem least {charge : Nat} (positive : 0 < charge) :
    cap (required charge - 1) < charge := by
  unfold required cap
  omega

theorem monotone {n m : Nat} (le : n ≤ m) : cap n ≤ cap m := by
  unfold cap
  omega

theorem afterRefund {gas base child charge : Nat}
    (paid : base ≤ gas) (sent : child ≤ gas - base) (fits : charge ≤ child) :
    gas - (base+child) + (child-charge) = gas - (base+charge) ∧
    gas - (base+child) + (child-charge) + base + charge = gas := by omega

theorem noWrap {gas base request charge : Nat}
    (width : gas < 2^64) (paid : base ≤ gas)
    (fits : charge ≤ forward (gas-base) request) :
    let child := forward (gas-base) request
    base + child < 2^64 ∧ base + charge < 2^64 ∧
      gas - (base + child) + (child - charge) < 2^64 := by
  have bound := (ceiling (gas-base) request).1
  dsimp
  omega

end Ghost.Meter

#print axioms Ghost.Meter.exactCap
#print axioms Ghost.Meter.exactCall
#print axioms Ghost.Meter.ceiling
#print axioms Ghost.Meter.maximum
#print axioms Ghost.Meter.oneMore
#print axioms Ghost.Meter.tight
#print axioms Ghost.Meter.least
#print axioms Ghost.Meter.monotone
#print axioms Ghost.Meter.afterRefund
#print axioms Ghost.Meter.noWrap
