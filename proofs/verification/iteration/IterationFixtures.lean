import IterationPrefix

namespace Ghost.Iteration

-- Block labels start at one. Zero marks a nil previous or current header.
structure Probe where
  reply : Reply Nat Nat
  offset : Nat
  remaining : Nat
  cached : Nat
  pending : Nat
  previous : Nat
  current : Nat
deriving DecidableEq, Repr

structure Row where
  headers : List (Option Nat)
  bodies : List (Option Nat)
  ops : List Op
  probes : List Probe
deriving DecidableEq, Repr

structure ScheduleRow where
  counts : List Nat
  headers : List (Option Nat)
  wins : Nat
  delivered : List (Option Nat)
  tasks : List (Nat × Nat)
deriving DecidableEq, Repr

def probes (validate : Nat → Option Nat) (blocks : List Nat) :
    Cursor Nat → List Op → Option (List Probe)
  | _, [] => some []
  | it, op :: ops => do
    let (next, answer) ← run validate blocks it op
    let sample : Probe := ⟨answer, processed next, remaining blocks next,
      next.cache.length, next.queue.length, (previous blocks next).getD 0,
      (current blocks next).getD 0⟩
    let rest ← probes validate blocks next ops
    some (sample :: rest)

def replay (r : Row) : Option (List Probe) :=
  let blocks := (List.range r.headers.length).map (· + 1)
  let validate := fun i => (r.bodies[i - 1]?).join
  probes validate blocks (start r.headers) r.ops

def replaySchedule (r : ScheduleRow) : List (Option Nat) × List (Nat × Nat) :=
  let blocks := (List.range r.headers.length).map (· + 1)
  let count := fun i => r.counts[i - 1]?.getD 0
  let events := forward 1 count r.wins (blocks.zip r.headers)
  (published events, (requests events).map (fun req => (req.2, taskCount 3 (count req.2))))

end Ghost.Iteration
