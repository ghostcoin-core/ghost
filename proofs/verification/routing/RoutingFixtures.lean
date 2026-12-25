import RoutingKnown

namespace Ghost.Routing

structure SkipCase where
  layers : Snapshots
  results : List Bool
deriving DecidableEq, Repr

structure ClockCase where
  time : Timing
  decision : Admission
deriving DecidableEq, Repr

structure Observation where
  normal : Bool
  index : Nat
  errorTag : Nat
  queued : Nat
  ignored : Nat
  added : List Nat
  reported : List Nat
deriving DecidableEq, Repr

structure RouteCase where
  ctx : Context
  post : Option Nat
  rows : List Row
  observed : Observation
deriving DecidableEq, Repr

def errorTag : Err → Nat
  | none => 0
  | some (.supplied tag _) => tag
  | some (.late _ _) => 100

def observe (r : Result) : Observation :=
  let (normal, answer) := match r.exit with
    | .normal position => (true, position)
    | .returned position => (false, position)
  let counts := r.events.foldl (fun pair e => match e with
    | .stats queued ignored => (pair.1 + queued, pair.2 + ignored)
    | _ => pair) (0, 0)
  let reported := r.events.filterMap fun | .report i _ => some i | _ => none
  ⟨normal, answer.index, errorTag answer.err, counts.1, counts.2, additions r.events, reported⟩

def replay (r : RouteCase) : Observation :=
  observe (match r.post with
    | none => start r.ctx r.rows
    | some i => postLoop i (r.rows.drop i))

end Ghost.Routing
