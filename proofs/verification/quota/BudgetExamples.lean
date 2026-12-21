import QuotaWindow
import ProbeLimit
import CountRows

namespace Ghost.Quota

def testReader (stop : Nat) (later : Bool) : Reader := fun i =>
  if i < stop then .stored 0 else if later then .stored 1 else .missing

def agrees (c : CountCase) :=
  let a := countAt (testReader c.boundary false) 0
  let b := countAt (testReader c.boundary true) 0
  a.count == some c.found && b.count == some c.found && c.found == c.boundary &&
  a.positions == b.positions && a.positions.length == c.probes &&
  a.fetched == c.fetchedWhenAbsent && b.fetched == c.fetchedWhenLater

theorem measuredCounts :
    measured.length = 11 ∧ measured.all agrees = true := by decide +kernel

theorem measuredRoom :
    budgets.length = 8 ∧ budgets.all (fun p => room p.1 == p.2) = true := by decide

theorem measuredAnchors :
    anchors.length = 8 ∧ anchors.all (fun p => anchor p.1 == p.2) = true := by decide

theorem maxBudget : room maximum = 11184128 ∧ room maximum < capacity := by decide

theorem smallestBudget : admit 65 [some 1,some 3,some 4,some 2] = some 0 ∧
    admit 65 [some 1,some 3,some 4,some 3] = none := by decide

theorem fullRange : (countAt (testReader capacity false) 0).count = some capacity ∧
    (countAt (testReader 0 false) 0).positions.length = 33 := by decide +kernel

end Ghost.Quota

#print axioms Ghost.Quota.measuredCounts
#print axioms Ghost.Quota.measuredRoom
#print axioms Ghost.Quota.measuredAnchors
#print axioms Ghost.Quota.maxBudget
#print axioms Ghost.Quota.smallestBudget
#print axioms Ghost.Quota.fullRange
