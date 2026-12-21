import AcceptedWork

namespace Ghost.Best

-- Translate the starting height and accumulated work without changing
-- the suffix or parent links. For actual records the shifted numbers
-- and totals must still fit their machine words.
def translate (s : Store) (blocks work : Nat) : Store :=
  {s with
    start := blocks + s.start
    number := fun x => blocks + s.number x
    work := fun x => work + s.work x}

variable {s : Store} {a b : Path} {x : Id}

theorem unchangedLinks (link : Linked s a) (h w : Nat) : Linked (translate s h w) a := by
  refine ⟨link.base,?_,link.parent⟩
  intro i y atHeight
  simp only [translate,link.number atHeight,Nat.add_assoc]

theorem unchangedLookup (s : Store) (a : Path) (h w n : Nat) :
    lookup (translate s h w) a (h+n) = lookup s a n := by
  simp only [lookup,translate,Nat.add_lt_add_iff_left,Nat.add_sub_add_left]

theorem unchangedDepth (s : Store) (a : Path) (h w : Nat) (x : Id) :
    confirms (translate s h w) a x = confirms s a x := by
  have n : (translate s h w).number x = h+s.number x := rfl
  rw [confirms,n,unchangedLookup,confirms]
  simp only [height,translate,Nat.add_assoc,Nat.add_sub_add_left]

theorem unchangedWalk (s : Store) (a : Path) (n x h w : Nat) :
    walk (translate s h w) a n x = walk s a n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk]
    split
    · rfl
    · exact congrArg (add x) (ih _)

theorem unchangedCost (s : Store) (a b : Path) (h w : Nat) :
    replacement (translate s h w) a b = replacement s a b := by
  rw [replacement,replacement,unchangedWalk]
  rfl

theorem unchangedSelection (s : Store) (a b : Path) (x h w : Nat) :
    admit (translate s h w) a b x = admit s a b x := by
  have same := unchangedCost s a (b++[x]) h w
  have newWork : score (translate s h w) a = w+score s a := rfl
  simp only [admit,same,newWork]
  simp only [translate,Nat.add_le_add_iff_left,height,Nat.add_assoc,Nat.add_sub_add_left]

end Ghost.Best

#print axioms Ghost.Best.unchangedLinks
#print axioms Ghost.Best.unchangedLookup
#print axioms Ghost.Best.unchangedDepth
#print axioms Ghost.Best.unchangedWalk
#print axioms Ghost.Best.unchangedCost
#print axioms Ghost.Best.unchangedSelection
