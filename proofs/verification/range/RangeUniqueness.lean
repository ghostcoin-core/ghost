import CheckedRoot

namespace Ghost.Range

variable {K : Hash} {xs ys roots other : List Node} {h : Nat}
  {x y : Node} {hs : List Nat}

theorem fixedTree (a : Perfect K h xs x) (b : Perfect K h ys y) (same : xs = ys) : x = y := by
  induction a generalizing ys y with
  | one u =>
    cases b with
    | one v => exact (List.cons.inj same).1
  | join l _ first second =>
    cases b with
    | join t u =>
      obtain ⟨left,right⟩ := List.append_inj same
        ((perfectLayout l).1.trans (perfectLayout t).1.symm)
      rw [first t left,second u right]

theorem fixedForest (a : Forest K hs xs roots) (b : Forest K hs ys other)
    (same : xs = ys) : roots = other := by
  induction a generalizing ys other with
  | nil => cases b; rfl
  | cons tree _ ih =>
    cases b with
    | cons t u =>
      obtain ⟨left,right⟩ := List.append_inj same
        ((perfectLayout tree).1.trans (perfectLayout t).1.symm)
      rw [fixedTree tree t left,ih u right]

theorem fullMatchesPeaks (a : Forest K (peaks xs.length) xs roots)
    (limit : xs.length < 2^64) (pos : 0 < xs.length) :
    fromLeaves K xs = fromPeaks K xs.length roots := by
  rw [checkedRoot K limit pos,fromForest a limit pos,fixedForest a (built K limit).1 rfl]

end Ghost.Range

#print axioms Ghost.Range.fixedTree
#print axioms Ghost.Range.fixedForest
#print axioms Ghost.Range.fullMatchesPeaks
