import CacheWork

namespace Ghost.CacheCut

-- The instrumented Rust run reports every row's occupancy before and
-- after the change, the number of visits, and exact equality of all cached
-- values against the original full sweep.
structure Probe where
  low : Nat
  last : Nat
  before : List (List Bool)
  count : Nat
  after : List (List Bool)
  equal : Bool

def restore (rows : List (List Bool)) : Cache Unit := fun k =>
  let row := rows[k]?.getD []
  ⟨row.length,fun i => if row[i]?.getD false then some () else none⟩

def view (c : Cache α) : List (List Bool) :=
  (List.range depth).map fun k =>
    (List.range (c k).length).map fun i => ((c k).slot i).isSome

def replay (p : Probe) : Bool :=
  let c := restore p.before
  p.equal && p.before.length == depth && visits c p.low p.last depth == p.count &&
    view (cut depth c p.low p.last) == p.after

-- Three legal instants on the same shared cache: empty, the first row
-- published, then its parent published. Heights above the parent stay empty.
def firstRow := publish (cold Nat) 0 0 17
def secondRow := publish firstRow 1 0 23
def source (t : Nat) := if t = 0 then cold Nat else if t = 1 then firstRow else secondRow

theorem sourceReachable (t : Nat) : Reachable depth 0 (source t) := by
  have one : Reachable depth 0 firstRow :=
    .fill .sentinel (by decide) (by decide) rfl (by trivial) 17
  have two : Reachable depth 0 secondRow :=
    .fill one (by decide) (by decide) rfl (by simp [ReadyAt,ready,firstRow,publish,Row.put,cold]) 23
  unfold source
  split
  · exact .sentinel
  split
  · exact one
  · exact two

theorem sourceShared : Shared source := by
  have one : Retains (cold Nat) firstRow := publishRetains rfl 17
  have two : Retains firstRow secondRow := publishRetains rfl 23
  intro t u le
  unfold source
  repeat' first | split
  all_goals first | exact retainsRefl _ | exact one | exact two | exact retainsTrans one two | omega

def bottomUp (k _ : Nat) := if k = 0 then 0 else 2
def topDown (k _ : Nat) := if k = 0 then 2 else 0

theorem topDownCopy : Reachable depth 0 (copied source topDown) := by
  apply Reachable.clone sourceReachable sourceShared
  intro k i bound
  simp [topDown,parentFirst]

theorem bottomUpNotOrdered : ¬ Ordered depth bottomUp :=
  fun ordered => (by unfold parentFirst; decide : ¬ parentFirst 2 0) (ordered 0 0 (by decide))

theorem bottomUpDifference :
    ((cut depth (copied source bottomUp) 0 1) 1).slot 0 = some 23 ∧
    ((full depth (copied source bottomUp) 0 1) 1).slot 0 = none := by decide

#print axioms sourceReachable
#print axioms sourceShared
#print axioms topDownCopy
#print axioms bottomUpNotOrdered
#print axioms bottomUpDifference

end Ghost.CacheCut
