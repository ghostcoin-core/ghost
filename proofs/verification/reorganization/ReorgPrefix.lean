import ReorgWalk

namespace Ghost.Reorganization
open HeadPublication

structure Cuts where
  lost : List Block
  gained : List Block
  left : List Block
  right : List Block

def cuts (a b : Block) (xs ys : List Block) :=
  if a.head.number > b.head.number then
    let r := lower b.head.number (a :: xs)
    Cuts.mk r.1 [] r.2 (b :: ys)
  else
    let r := lower a.head.number (b :: ys)
    Cuts.mk [] r.1 (a :: xs) r.2

def complete (c : Cuts) (p : Plan) :=
  Plan.mk p.anchor (c.lost ++ p.dropped) (c.gained ++ p.added)

theorem cutShape (a b : Block) (xs ys : List Block) :
    let c := cuts a b xs ys
    c.lost ++ c.left = a :: xs ∧ c.gained ++ c.right = b :: ys ∧
    (c.lost = [] ∨ c.gained = []) ∧
    (∀ x rest, c.left = x :: rest → x.head.number = min a.head.number b.head.number) ∧
    (∀ y rest, c.right = y :: rest → y.head.number = min a.head.number b.head.number) := by
  by_cases h : a.head.number > b.head.number
  · have r := lowerParts b.head.number (a :: xs)
    simp [cuts,h,r.1,Nat.min_eq_right (Nat.le_of_lt h)]
    exact r.2.2
  · have r := lowerParts a.head.number (b :: ys)
    simp [cuts,h,r.1,Nat.min_eq_left (Nat.le_of_not_lt h)]
    exact r.2.2

theorem cutEquation (a b : Block) (xs ys : List Block) :
    let c := cuts a b xs ys
    walk (a :: xs) (b :: ys) = extend c.lost c.gained (align c.left c.right) := by
  by_cases h : a.head.number > b.head.number <;> simp [cuts,walk,h]

theorem extendedIff (c : Cuts) (result : Search) (p : Plan) :
    extend c.lost c.gained result = .ok p ↔
    ∃ q, result = .ok q ∧ p = complete c q := by
  cases result <;> simp [complete, extend, eq_comm]

theorem walkIff (a b : Block) (xs ys : List Block) (p : Plan) :
    let c := cuts a b xs ys
    walk (a :: xs) (b :: ys) = .ok p ↔
    ∃ q, paired c.left c.right q ∧ p = complete c q := by
  dsimp only
  rw [cutEquation, extendedIff]
  simp only [alignIff]

theorem cutError (a b : Block) (xs ys : List Block) (e : Failure) :
    let c := cuts a b xs ys
    walk (a :: xs) (b :: ys) = .stop e ↔ align c.left c.right = .stop e := by
  dsimp only
  rw [cutEquation]
  cases align (cuts a b xs ys).left (cuts a b xs ys).right <;> simp [extend]

theorem exhaustedLowerOld (a b : Block) (xs ys : List Block)
    (taller : a.head.number > b.head.number)
    (miss : ∀ x ∈ a :: xs, x.head.number ≠ b.head.number) :
    walk (a :: xs) (b :: ys) = .stop .old := by
  rw [walk, if_pos taller]
  dsimp only
  rw [(lowerMissing _ _).mpr miss]
  rfl

theorem exhaustedLowerNew (a b : Block) (xs ys : List Block)
    (taller : a.head.number < b.head.number)
    (miss : ∀ x ∈ b :: ys, x.head.number ≠ a.head.number) :
    walk (a :: xs) (b :: ys) = .stop .replacement := by
  rw [walk, if_neg (Nat.not_lt_of_ge (Nat.le_of_lt taller))]
  dsimp only
  rw [(lowerMissing _ _).mpr miss]
  rfl

-- A path read from (hash, number) parent keys gives both the height
-- distance and the hash reached by peeling exactly that many blocks.
def back (parent : Nat → Nat) : Nat → Nat → Nat
  | 0, h => h
  | k + 1, h => back parent k (parent h)

theorem pathLength (parent : Nat → Nat) (left : List Block) (a b : Block)
    (xs ys : List Block) (parts : a :: xs = left ++ b :: ys)
    (valid : linked parent (a :: xs)) :
    a.head.number = b.head.number + left.length ∧
    back parent left.length a.head.hash = b.head.hash := by
  induction left generalizing a xs with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at parts
    rw [parts.1]
    simp [back]
  | cons v vs ih =>
    simp only [List.cons_append, List.cons.injEq] at parts
    cases xs with
    | nil => simp at parts
    | cons c cs =>
      obtain ⟨step, name, tail⟩ := valid
      obtain ⟨size, hash⟩ := ih c cs parts.2 tail
      rw [List.length_cons, back, name, hash]
      exact ⟨by omega,rfl⟩

theorem synchronized (parent : Nat → Nat) (left right : List Block) {firstHeight : Nat}
    (first : ∀ x s, left = x :: s → x.head.number = firstHeight)
    (second : ∀ x s, right = x :: s → x.head.number = firstHeight)
    (old : linked parent left) (new : linked parent right)
    (q : Plan) (a : Block) (u v : List Block)
    (l : left = q.dropped ++ q.anchor :: u)
    (r : right = q.added ++ a :: v) (diff : unequal q.dropped q.added) :
    q.anchor.head.number = a.head.number := by
  cases left with
  | nil => simp at l
  | cons x xs =>
    cases right with
    | nil => simp at r
    | cons y ys =>
      have ha := first _ _ rfl
      have hb := second _ _ rfl
      have o := (pathLength _ _ _ _ _ _ l old).1
      have n := (pathLength _ _ _ _ _ _ r new).1
      have same := unequalLength _ _ diff
      omega

end Ghost.Reorganization

#print axioms Ghost.Reorganization.cutShape
#print axioms Ghost.Reorganization.cutEquation
#print axioms Ghost.Reorganization.extendedIff
#print axioms Ghost.Reorganization.walkIff
#print axioms Ghost.Reorganization.cutError
#print axioms Ghost.Reorganization.exhaustedLowerOld
#print axioms Ghost.Reorganization.exhaustedLowerNew
#print axioms Ghost.Reorganization.pathLength
#print axioms Ghost.Reorganization.synchronized
