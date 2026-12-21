import RangeStack

namespace Ghost.Range

-- Pop only for a pair of equal heights. The earlier tree goes on the left.
def carry (K : Hash) : Stack → Nat → Node → Stack
  | [], h, x => [(h,x)]
  | (k,y)::s, h, x => if k = h then carry K s (h+1) (merge K y x) else (h,x)::(k,y)::s

def checkedCarry (K : Hash) : Stack → Nat → Node → Option Stack
  | [], h, x => some [(h,x)]
  | (k,y)::s, h, x =>
    if k = h then (checkedParent K y x).bind (checkedCarry K s (h+1))
    else some ((h,x)::(k,y)::s)

variable {K : Hash} {xs ys : List Node} {s : Stack} {h : Nat} {x : Node}

theorem addTree (base : Stacked K xs s) (tree : Perfect K h ys x)
    (min : ∀ k ∈ levels s, h ≤ k) : Stacked K (xs++ys) (carry K s h x) := by
  induction base generalizing ys h x with
  | empty =>
    rw [carry]
    exact .push .empty tree (by simp [above,levels])
  | @push pre rem k y z old last more ih =>
    rw [topLevels] at min
    rw [carry]
    split
    · rename_i eq
      subst k
      rw [List.append_assoc]
      exact ih (.join last tree) more
    · have le := min k (by simp)
      apply Stacked.push (.push old last more) tree
      intro m mem
      rw [topLevels] at mem
      simp only [List.mem_append,List.mem_singleton] at mem
      rcases mem with v|rfl
      · have lt := more m v
        omega
      · omega

theorem carryOK (base : Stacked K xs s) (tree : Perfect K h ys x)
    (fit : weight (xs++ys) < capacity) : checkedCarry K s h x = some (carry K s h x) := by
  induction base generalizing ys h x with
  | empty => rfl
  | @push pre rem k y z _ last _ ih =>
    rw [checkedCarry,carry]
    split
    · rename_i same
      subst k
      rw [List.append_assoc] at fit
      have room : y.work + x.work < capacity := by
        rw [(perfectLayout last).2,(perfectLayout tree).2]
        rw [weightAppend,weightAppend] at fit
        omega
      rw [checkedParent,if_pos room,Option.bind_some]
      exact ih (.join last tree) fit
    · rfl

theorem carrySuccess (K : Hash) (s : Stack) (h : Nat) (x : Node) {t : Stack}
    (hit : checkedCarry K s h x = some t) : t = carry K s h x := by
  induction s generalizing h x with
  | nil => exact (Option.some.inj hit).symm
  | cons a s ih =>
    obtain ⟨k,y⟩ := a
    rw [checkedCarry] at hit
    rw [carry]
    split at hit
    · rename_i eq
      rw [if_pos eq]
      rw [checkedParent] at hit
      split at hit
      · exact ih _ _ hit
      · contradiction
    · rename_i ne
      rw [if_neg ne]
      exact (Option.some.inj hit).symm

end Ghost.Range

#print axioms Ghost.Range.addTree
#print axioms Ghost.Range.carryOK
#print axioms Ghost.Range.carrySuccess
