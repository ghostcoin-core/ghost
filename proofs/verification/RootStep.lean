-- Projected decision points and lookup costs of the pinned node.
namespace Ghost.Root

-- Project one (kind, root) pair at a time. The height comparison
-- includes the common ancestor. The candidate block is excluded.
def probe (side : Bool) (first : Option Nat) (fork : Nat) : Bool :=
  !side && first.any (fun n => decide (n ≤ fork))

inductive Answer where
  | accept
  | absent
  | unavailable
  | fault
  deriving DecidableEq

def lookup (side : Bool) (first : Option Nat) (fork : Nat)
    (ready readOK headerOK stable : Bool) : Answer :=
  if !ready then .unavailable
  else if !readOK then .fault
  else if probe side first fork && !headerOK then .fault
  else if !stable then .unavailable
  else if side || probe side first fork then .accept else .absent

-- A call to the full node may use the parent walk on an unavailable
-- index. A bad entry or unreadable header is a separate result.
def nodeDecision (walk : Bool) : Answer → Bool
  | .accept => true
  | .unavailable => walk
  | _ => false

def removeAt (prior : Option Nat) (height : Nat) : Bool :=
  prior.any (fun n => decide (n = height))

-- none means the projection detected an inconsistent prior entry.
-- some none is a successful change that leaves no first height.
def patch (fork : Nat) (prior : Option Nat) (removed : Bool) (added : Option Nat) :
    Option (Option Nat) :=
  match added with
  | none => some (if removed then none else prior)
  | some n =>
    if !removed then
      match prior with
      | some stored => if stored ≤ fork then some prior else none
      | none => some (some n)
    else some (some n)

structure Reads where
  headers : Nat
  canonical : Nat
  heads : Nat
  heights : Nat
  deriving DecidableEq

-- Counts for the successful read path after receiving the parent.
def reads (depth : Nat) (fetch : Bool) : Reads :=
  let extra := if fetch then 1 else 0
  ⟨1 * depth + 1 * extra, 1 * depth + 4 + 1 * extra, 2, 1⟩

-- These labels stand for header references and digest observations.
-- The walk stops at the first match and keeps its canonical value.
def atBoundary (canonical observed : Nat) : Bool := decide (canonical = observed)
def saveFork (canonical : Nat) := canonical
def walkHashes (depth : Nat) : Nat := 1 * depth + 1

-- The right side is only evaluated for distinct references.
def needsHashes (old cur : Nat) : Bool := decide (old ≠ cur)
def separateParents (old cur left right : Nat) : Bool :=
  needsHashes old cur && decide (left ≠ right)

end Ghost.Root
