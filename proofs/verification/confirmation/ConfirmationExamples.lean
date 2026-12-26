import ConfirmationInputs
import ConfirmationFrame
import EvidenceBounds

namespace Ghost.Confirmation
open Fixture

theorem layout :
    Observed.widths = [maxItems,maxListBytes,maxEnvelope,446,coinSize,dataSize,472,
      11,75,107,127,159,1638591,380,16] ∧
    Observed.kinds = [accountType,coinType,dataType] ∧ Observed.settle = 2 ∧
    Observed.reserve = reserve ∧ Observed.maxAmount = maxAmount := by decide

-- The full and sampled APIs receive the same ordered lists, but have
-- different retained inputs, network tests and supported actions.
set_option maxHeartbeats 5000000 in
theorem compiledCases :
    Observed.cases.length = 220 ∧ Observed.cases.all check = true := by decide

def retained : Inclusion := ⟨1,5,40,0,77⟩

theorem firstInclusion :
    let b := testBody 0 0 0
    let current := view (checkedHeader b 0) 0
    pending (ops 0 0) (track operationsCodec current (approved 0 0)) current 5 b =
      .ok retained := by decide

def recheck (network first : Nat) (path : List Nat) (parent : Option Nat) :=
  let tip := first + path.length - 1
  let now : View := ⟨network,11,tip,first,List.replicate path.length ⟨none⟩,path,parent⟩
  let full := if (headerAt now 5).isSome then 1 else 0
  let atHeight := (hashAt now 5).getD 0
  let status := match depthAt retained now,settledAt retained now with
    | .ok depth,.ok yes => [0,depth,if yes then 1 else 0]
    | .failed x,.failed y => if x = y then [code x,0,0] else []
    | _,_ => []
  [network,tip,full,atHeight] ++ status

theorem compiledRechecks : Observed.rechecks = [
    recheck 1 5 [40] none,
    recheck 1 5 [40,41] none,
    recheck 1 5 [40,41,42] none,
    recheck 1 4 [39] none,
    recheck 1 4 [39,55,56,57] none,
    recheck 1 6 [41,42,43] (some 40),
    recheck 2 5 [40,41,42] none,
    recheck 1 5 [40,64] none,
    recheck 1 4 [39,40,64,65] none] := by decide

-- The budget rows use positive lengths and a header with different roots.
-- Reaching the transaction-root comparison distinguishes passing the
-- local budget from an early body rejection without allocating huge lists.
def budgetCase : List Nat → Bool
  | [count,txBytes,rBytes,err] =>
    code (if allowance count count txBytes rBytes then .transactions else .body) == err
  | _ => false

theorem compiledLimits :
    Observed.budgets.length = 7 ∧ Observed.budgets.all budgetCase = true ∧
    Observed.endSlots = [0,1,127,128,255,256,4095] := by decide

end Ghost.Confirmation

#print axioms Ghost.Confirmation.layout
#print axioms Ghost.Confirmation.compiledCases
#print axioms Ghost.Confirmation.firstInclusion
#print axioms Ghost.Confirmation.compiledRechecks
#print axioms Ghost.Confirmation.compiledLimits
