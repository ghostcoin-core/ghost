import ReorgLayout

namespace Ghost.Reorganization
open HeadPublication

theorem lowerParts (n : Nat) (xs : List Block) :
    (lower n xs).1 ++ (lower n xs).2 = xs ∧
    (∀ x ∈ (lower n xs).1, x.head.number ≠ n) ∧
    (∀ x rest, (lower n xs).2 = x :: rest → x.head.number = n) := by
  induction xs with
  | nil => simp [lower]
  | cons x xs ih =>
    by_cases hit : x.head.number = n
    · simp [lower, hit]
    · simpa [lower, hit, ih.1] using ih.2

theorem lowerFirst (n : Nat) (before : List Block) (x : Block) (xs : List Block)
    (miss : ∀ b ∈ before, b.head.number ≠ n) (hit : x.head.number = n) :
    lower n (before ++ x :: xs) = (before, x :: xs) := by
  induction before with
  | nil => simp [lower, hit]
  | cons y ys ih =>
    rw [List.forall_mem_cons] at miss
    simp [lower, miss.1, ih miss.2]

theorem lowerMissing (n : Nat) (xs : List Block) :
    (lower n xs).2 = [] ↔ ∀ b ∈ xs, b.head.number ≠ n := by
  induction xs with
  | nil => simp [lower]
  | cons x xs ih =>
    by_cases eq : x.head.number = n <;> simp [lower, eq, ih]

theorem unequalLength (xs ys : List Block) (diff : unequal xs ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [unequal]
  | cons a as ih =>
    cases ys with
    | nil => simp [unequal] at diff
    | cons b bs => simp [ih _ diff.2]

theorem unequalAt (xs ys : List Block) (diff : unequal xs ys)
    (i : Nat) (hi : i < xs.length) (hj : i < ys.length) :
    xs[i].head.hash ≠ ys[i].head.hash := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons a as ih =>
    cases ys with
    | nil => simp at hj
    | cons b bs =>
      cases i with
      | zero => exact diff.1
      | succ i =>
        exact ih bs diff.2 i (by simpa using hi) (by simpa using hj)

theorem alignFound (xs ys : List Block) (p : Plan) (found : align xs ys = .ok p) :
    paired xs ys p := by
  induction xs generalizing ys p with
  | nil => simp [align] at found
  | cons a as ih =>
    cases ys with
    | nil => simp [align] at found
    | cons b bs =>
      by_cases same : a.head.hash = b.head.hash
      · simp [align, same] at found
        subst p
        exact ⟨as, bs, b, rfl, rfl, same, trivial⟩
      · cases h : align as bs with
        | stop why => simp [align, same, h, extend] at found
        | ok rest =>
          simp [align, same, h, extend] at found
          subst p
          obtain ⟨u,v,c,ha,hb,eq,ne⟩ := ih bs rest h
          exact ⟨u,v,c,congrArg (a :: ·) ha,congrArg (b :: ·) hb,eq,same,ne⟩

theorem alignFirst (left right : List Block) (diff : unequal left right)
    (a b : Block) (same : a.head.hash = b.head.hash) (xs ys : List Block) :
    align (left ++ a :: xs) (right ++ b :: ys) = .ok ⟨a,left,right⟩ := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => simp [align, same]
    | cons => simp [unequal] at diff
  | cons x xs' ih =>
    cases right with
    | nil => simp [unequal] at diff
    | cons y ys' => simp [align, diff.1, ih ys' diff.2, extend]

theorem alignIff (xs ys : List Block) (p : Plan) :
    align xs ys = .ok p ↔ paired xs ys p := by
  refine ⟨alignFound xs ys p, ?_⟩
  rintro ⟨u,v,b,rfl,rfl,same,diff⟩
  exact alignFirst _ _ diff _ _ same _ _

theorem noAnchor (xs ys : List Block) :
    (∃ e, align xs ys = .stop e) ↔ ¬∃ p, paired xs ys p := by
  simp only [← alignIff]
  cases align xs ys <;> simp

theorem emptyOld (ys : List Block) : walk [] ys = .stop .current := rfl

theorem exhaustedOld (xs ys : List Block) (diff : unequal xs ys) (tail : List Block) :
    align xs (ys ++ tail) = .stop .old := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [unequal] at diff
    | cons y ys => simp [align, diff.1, ih ys diff.2, extend]

theorem exhaustedNew (xs ys : List Block) (diff : unequal xs ys)
    (a : Block) (tail : List Block) :
    align (xs ++ a :: tail) ys = .stop .replacement := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp [unequal] at diff
  | cons x xs ih =>
    cases ys with
    | nil => simp [unequal] at diff
    | cons y ys => simp [align, diff.1, ih ys diff.2, extend]

end Ghost.Reorganization

#print axioms Ghost.Reorganization.lowerParts
#print axioms Ghost.Reorganization.lowerFirst
#print axioms Ghost.Reorganization.lowerMissing
#print axioms Ghost.Reorganization.unequalLength
#print axioms Ghost.Reorganization.unequalAt
#print axioms Ghost.Reorganization.alignFound
#print axioms Ghost.Reorganization.alignFirst
#print axioms Ghost.Reorganization.alignIff
#print axioms Ghost.Reorganization.noAnchor
#print axioms Ghost.Reorganization.emptyOld
#print axioms Ghost.Reorganization.exhaustedOld
#print axioms Ghost.Reorganization.exhaustedNew
