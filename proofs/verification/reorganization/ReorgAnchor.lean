import ReorgPrefix

namespace Ghost.Reorganization
open HeadPublication

theorem linkedTail (parent : Nat → Nat) (x : Block) (xs : List Block)
    (path : linked parent (x :: xs)) : linked parent xs := by
  cases xs with
  | nil => trivial
  | cons b bs => exact path.2.2

theorem linkedSuffix (parent : Nat → Nat) (xs ys : List Block)
    (path : linked parent (xs ++ ys)) : linked parent ys := by
  induction xs with
  | nil => exact path
  | cons x xs ih => exact ih (linkedTail parent x _ path)

-- Identify the anchor using both height and hash. The two observations
-- of the block body are deliberately allowed to differ here.
def anchorAt (xs ys : List Block) (p : Plan) :=
  ∃ u v other, xs = p.dropped ++ p.anchor :: u ∧
    ys = p.added ++ other :: v ∧ p.anchor.head = other.head

theorem common (parent : Nat → Nat) (a b : Block) (xs ys : List Block)
    (old : linked parent (a :: xs)) (new : linked parent (b :: ys))
    (p : Plan) (found : walk (a :: xs) (b :: ys) = .ok p) :
    anchorAt (a :: xs) (b :: ys) p := by
  let c := cuts a b xs ys
  obtain ⟨l,r,_,first,second⟩ := cutShape a b xs ys
  obtain ⟨q,h,rfl⟩ := (walkIff a b xs ys p).mp found
  obtain ⟨u,v,other,left,right,same,diff⟩ := h
  have ol : linked parent c.left := linkedSuffix parent c.lost _ (l.symm ▸ old)
  have nr : linked parent c.right := linkedSuffix parent c.gained _ (r.symm ▸ new)
  have eq := synchronized parent c.left c.right first second ol nr q other u v left right diff
  refine ⟨u,v,other,?_,?_,?_⟩
  · rw [← l, left]
    simp [complete]
  · rw [← r, right]
    simp [complete]
  · change Head.mk q.anchor.head.number q.anchor.head.hash = Head.mk other.head.number other.head.hash
    rw [eq, same]

theorem distances (parent : Nat → Nat) (a b : Block) (xs ys : List Block)
    (old : linked parent (a :: xs)) (new : linked parent (b :: ys))
    (p : Plan) (found : walk (a :: xs) (b :: ys) = .ok p) :
    a.head.number = p.anchor.head.number + p.dropped.length ∧
    b.head.number = p.anchor.head.number + p.added.length ∧
    back parent p.dropped.length a.head.hash = p.anchor.head.hash ∧
    back parent p.added.length b.head.hash = p.anchor.head.hash := by
  obtain ⟨u,v,c,l,r,same⟩ := common parent a b xs ys old new p found
  obtain ⟨da,ha⟩ := pathLength _ _ _ _ _ _ l old
  obtain ⟨db,hb⟩ := pathLength _ _ _ _ _ _ r new
  rw [← same] at db hb
  exact ⟨da,db,ha,hb⟩

def heights (xs : List Block) := xs.map (fun b => b.head.number)

theorem pathNumbers (parent : Nat → Nat) (prefixes : List Block) (anchor : Block)
    (rest : List Block) (valid : linked parent (prefixes ++ anchor :: rest)) :
    heights prefixes.reverse = List.range' (anchor.head.number + 1) prefixes.length := by
  induction prefixes with
  | nil => rfl
  | cons x xs ih =>
    have tail := linkedTail parent x (xs ++ anchor :: rest) valid
    have ix := (pathLength parent (x :: xs) x anchor (xs ++ anchor :: rest)
      rest rfl valid).1
    simp only [List.reverse_cons, heights, List.map_append, List.map_cons, List.map_nil,
      List.length_cons, List.range'_concat, Nat.one_mul]
    rw [show x.head.number = anchor.head.number + 1 + xs.length from by
      simp only [List.length_cons] at ix
      omega]
    exact congrArg (· ++ [anchor.head.number + 1 + xs.length]) (ih tail)

theorem newNumbers (parent : Nat → Nat) (a b : Block) (xs ys : List Block)
    (old : linked parent (a :: xs)) (new : linked parent (b :: ys))
    (p : Plan) (found : walk (a :: xs) (b :: ys) = .ok p) :
    heights p.added.reverse = List.range' (p.anchor.head.number + 1) p.added.length ∧
    heights (intermediate p) = List.range' (p.anchor.head.number + 1) (p.added.length - 1) ∧
    cutoff p = p.anchor.head.number + (p.added.length - 1) := by
  obtain ⟨_,v,c,_,r,same⟩ := common parent a b xs ys old new p found
  rw [r] at new
  rw [same]
  refine ⟨pathNumbers _ _ _ _ new, ?_⟩
  unfold intermediate cutoff
  cases h : p.added with
  | nil => simp [heights, same]
  | cons d ds =>
    rw [h] at new
    have tail := linkedTail parent d (ds ++ c :: v) new
    refine ⟨pathNumbers _ _ _ _ tail,?_⟩
    cases ds with
    | nil => simp [same]
    | cons e es =>
      have k := (pathLength parent (e :: es) e c (es ++ c :: v) v rfl tail).1
      simpa using k

end Ghost.Reorganization

#print axioms Ghost.Reorganization.linkedTail
#print axioms Ghost.Reorganization.linkedSuffix
#print axioms Ghost.Reorganization.common
#print axioms Ghost.Reorganization.distances
#print axioms Ghost.Reorganization.pathNumbers
#print axioms Ghost.Reorganization.newNumbers
