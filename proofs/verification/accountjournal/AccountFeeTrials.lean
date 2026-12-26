import AccountOuter

namespace Ghost.AccountJournal

open Ghost.GasFees (Offer Usage Halt charged refund)

structure Visible where
  accounts : List (Option (Nat × Nat))
  counter : Nat
  deriving DecidableEq, Repr

structure CallTrial where
  seed : List (Address × Row)
  to : Address
  miner : Address
  offer : Offer
  halt : Halt
  extras : List Op
  measured : Usage
  used : Nat
  refunded : Nat
  samples : List (Command × Visible)

def visible (s : DB) : Visible :=
  let v := s.current.journal.values
  let watch : List Address := [101,102,103]
  ⟨watch.map (fun a => (nodeLive v a).map fun r => (r.obj.balance,r.obj.nonce)),v.refund⟩

def compareCalls (s : DB) : List (Command × Visible) → Bool
  | [] => true
  | (cmd,expected) :: tail =>
    match nodeStep s cmd with
    | none => false
    | some after => decide (visible after = expected) && compareCalls after tail

def compareCall (t : CallTrial) : Bool :=
  let start := fromRows t.seed
  let saved := (nodeSnapshot start).2
  match nodeTransaction saved 101 t.to t.miner t.offer t.extras t.halt t.measured.left with
  | none => false
  | some (after,u) =>
    let steps := program saved 101 t.to t.miner t.offer t.extras t.halt u
    decide (t.samples.map Prod.fst = [.save] ++ steps ++ [.restore 0]) &&
    decide (u = t.measured) && decide (charged t.offer u = t.used) &&
    decide (refund t.offer u = t.refunded) &&
    decide ((nodeRevert after 0).map visible = some (visible start)) &&
    compareCalls start t.samples

end Ghost.AccountJournal
