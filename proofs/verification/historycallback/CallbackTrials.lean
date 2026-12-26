import CallbackRead

namespace Ghost.HistoryCallback
open Ghost.ReceiptFields
open Ghost.HistoryRecords

inductive View where
  | missing
  | wrong (haveRows expected : Nat)
  | logs (kinds : List Kind)
  | invalid (p : Fault)
  deriving DecidableEq

structure Observed where
  result : View
  reads : Nat
  deriving DecidableEq

structure Trial where
  body : Option Nat
  source : Source
  actual : Observed

def fixture : Classifier where
  account
    | 1 => .coin
    | 2 => .data
    | _ => .other
  topic
    | 1 => .commit
    | 2 => .reveal
    | 3 => .policy
    | 4 => .dataCommit
    | 5 => .dataReveal
    | _ => .other

def observe : Verdict → View
  | .missing => .missing
  | .wrong a b => .wrong a b
  | .history (.records rows) => .logs (rows.map fun r => r.part.kind)
  | .history (.failure p) => .invalid p

def runTrial (t : Trial) : Observed :=
  let size : Growth := ⟨fun _ needed => needed,fun _ _ => Nat.le_refl _⟩
  let got := callback (optimizedReader (fun _ => 0)) size fixture t.body t.source
  ⟨observe got.result,got.accesses.length⟩

end Ghost.HistoryCallback
