import SortedRows

namespace Ghost.SortedWitness

-- Bit l records that the point reader found a stored sibling at the
-- given level and position. A clear bit indicates a default read.
def mask (ps : List Nat) (pos : Nat) :=
  (List.range height).foldl (fun bits l =>
    if ps.any (fun p => p >>> l == sibling (pos >>> l)) then bits + (1 <<< l) else bits) 0

def observed (o : Observed) : Bool :=
  let ps := o.records.map Prod.fst
  let inputs := ps.map fun p => Leaf.mk p 0 0 []
  let fields := if o.set == 3 then 74 else if o.set == 4 then 69 else 47
  uniqueWalk [] ps && dense inputs == o.chosen &&
    (List.range ps.length).all (fun i => ps.contains (o.stride*i)) &&
    (o.size == fields + 5 + height * 32) &&
    o.records.all (fun r => mask ps r.1 == r.2)

theorem exercised : rows.length = 12 ∧ (rows.filter Observed.chosen).length = 8 ∧
    rows.map Observed.set = [1,1,1,1,2,2,2,2,3,3,4,4] := by decide

set_option maxHeartbeats 1500000 in
theorem liveReads : rows.all observed = true := by decide

#print axioms exercised
#print axioms liveReads

end Ghost.SortedWitness
