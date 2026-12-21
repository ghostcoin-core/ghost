import RecoveredStatus

namespace Ghost.Recovery

structure Boundary where
  height : Nat
  hash : Nat
  deriving DecidableEq

structure Block where
  atBlock : Boundary
  parent : Nat
  entries : Spends
  deriving DecidableEq

def next (a : Boundary) (b : Block) :=
  b.atBlock.height = a.height + 1 ∧ b.parent = a.hash

inductive Linked : Boundary → List Block → Boundary → Prop
  | empty (s) : Linked s [] s
  | step {s b bs t} : next s b → Linked b.atBlock bs t → Linked s (b :: bs) t

variable {s t u : Boundary} {xs ys : List Block}

theorem covers (h : Linked s xs t) : t.height = s.height + xs.length := by
  induction h with
  | empty => rfl
  | step first _ ih => have := first.1; rw [List.length_cons]; omega

theorem splice (a : Linked s xs t) (b : Linked t ys u) : Linked s (xs ++ ys) u := by
  induction a with
  | empty => exact b
  | step first _ ih => exact .step first (ih b)

theorem reaches (h : Linked s xs t) (i : Nat) (hi : i < xs.length) :
    xs[i].atBlock.height = s.height + i + 1 := by
  induction h generalizing i with
  | empty => contradiction
  | step first _ ih =>
    cases i with
    | zero => exact first.1
    | succ i =>
      rw [List.getElem_cons_succ,ih,first.1]
      omega

theorem contiguous (h : Linked s xs t) (j : Nat) :
    s.height < j ∧ j ≤ t.height ↔ ∃ i, ∃ hi : i < xs.length, xs[i].atBlock.height = j := by
  have := covers h
  constructor
  · rintro ⟨after,last⟩
    refine ⟨j-s.height-1,by omega,?_⟩
    rw [reaches h]
    omega
  · rintro ⟨i,hi,rfl⟩
    rw [reaches h]
    omega

theorem unambiguous (h : Linked s xs t) {i j}
    (a : i < xs.length) (b : j < xs.length)
    (same : xs[i].atBlock.height = xs[j].atBlock.height) : i = j := by
  rw [reaches h,reaches h] at same
  omega

theorem splitAt (a : Linked s (xs ++ ys) u) : ∃ b, Linked s xs b ∧ Linked b ys u := by
  induction xs generalizing s with
  | nil => exact ⟨s,.empty _,a⟩
  | cons x xs ih =>
    cases a with
    | step first more =>
      obtain ⟨b,h,k⟩ := ih more
      exact ⟨b,.step first h,k⟩

theorem lastOf (h : Linked s xs t) {b} (last : xs.getLast? = some b) : b.atBlock = t := by
  induction h with
  | empty => contradiction
  | @step s a xs t _ h ih =>
    cases xs with
    | nil =>
      cases h
      exact (Option.some.inj last).symm ▸ rfl
    | cons => exact ih last

def extension (base tip : Nat) := tip-base

theorem newest (h : Linked s xs t) (prior : Nat) (old : prior = s.height + 2)
    (increasing : prior ≤ t.height) : xs.length = 2 + extension prior t.height := by
  have := covers h
  unfold extension
  omega

theorem shifted (a b n : Nat) : extension (n+a) (n+b) = extension a b := by
  unfold extension
  omega

theorem replacement (h : Linked s xs t) (k : Linked s ys u) (same : t.height = u.height) :
    xs.length = ys.length := by
  have := covers h
  have := covers k
  omega

end Ghost.Recovery

#print axioms Ghost.Recovery.covers
#print axioms Ghost.Recovery.splice
#print axioms Ghost.Recovery.reaches
#print axioms Ghost.Recovery.contiguous
#print axioms Ghost.Recovery.unambiguous
#print axioms Ghost.Recovery.splitAt
#print axioms Ghost.Recovery.lastOf
#print axioms Ghost.Recovery.newest
#print axioms Ghost.Recovery.shifted
#print axioms Ghost.Recovery.replacement
