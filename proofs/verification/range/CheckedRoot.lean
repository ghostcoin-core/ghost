import BuildRange

namespace Ghost.Range

def fromPeaks (K : Hash) (n : Nat) (roots : List Node) : Option Digest :=
  if roots.length = (peaks n).length then
    (runBag K roots).map (fun b => K (rootInput n b))
  else none

def fromLeaves (K : Hash) (xs : List Node) : Option Digest :=
  (checkedLeaves K [] xs).bind fun s => fromPeaks K xs.length (tips s)

variable {K : Hash} {xs roots : List Node} {n i : Nat} {root : Digest}

theorem fromForest (layout : Forest K (peaks n) xs roots) (fits : n < 2^64)
    (positive : 0 < n) :
    fromPeaks K n roots = if weight xs < capacity then some (commit K n roots) else none := by
  obtain ⟨_,len,sum⟩ := forestLayout layout
  have full : roots ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at len
    exact nonempty positive fits (List.eq_nil_of_length_eq_zero len.symm)
  rw [fromPeaks,if_pos len,runExact K full,sum]
  split <;> rfl

theorem checkedRoot (K : Hash) {xs : List Node} (fits : xs.length < 2^64)
    (positive : 0 < xs.length) :
    fromLeaves K xs = if weight xs < capacity then
      some (commit K xs.length (tips (build K xs))) else none := by
  have full := fromForest (built K fits).1 fits positive
  rw [fromLeaves]
  cases chk : checkedLeaves K [] xs with
  | some s =>
    have same : s = build K xs := addSuccess K xs chk
    rw [Option.bind_some,same,full]
  | none =>
    have overflow : ¬ weight xs < capacity := by
      intro room
      rw [addSafe .empty xs room] at chk
      contradiction
    rw [Option.bind_none,if_neg overflow]

theorem emptyRange (K : Hash) : fromLeaves K [] = none := by
  simp [fromLeaves,checkedLeaves,fromPeaks,tips,runBag]

theorem stackPosition (fits : xs.length < 2^64) (made : fromLeaves K xs = some root)
    (inside : i < xs.length) :
    ∃ x p, xs[i]? = some x ∧ p.count = xs.length ∧
      verify K root i x p = some (expected xs i) := by
  rw [checkedRoot K fits (by omega)] at made
  split at made
  · rename_i room
    rw [← Option.some.inj made]
    exact positionExists (built K fits).1 fits room inside
  · contradiction

end Ghost.Range

#print axioms Ghost.Range.fromForest
#print axioms Ghost.Range.checkedRoot
#print axioms Ghost.Range.emptyRange
#print axioms Ghost.Range.stackPosition
