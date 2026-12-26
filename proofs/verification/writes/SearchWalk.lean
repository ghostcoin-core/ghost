import SearchBits

namespace Ghost.Writes.Search

open Ghost.Writes.IndexSlots

structure Point where
  pos : Nat
  key : Nat
  deriving DecidableEq

-- A finite view of the reachable sparse references. No relation between
-- position order and key order is required.
inductive Tree where
  | leaf (point : Point)
  | branch (id level : Nat) (left right : Tree)
  deriving DecidableEq

def contains (e : Point) : Tree → Prop
  | .leaf p => p = e
  | .branch _ _ l r => contains e l ∨ contains e r

def ref : Tree → Nat
  | .leaf p => p.pos <<< 1
  | .branch id _ _ _ => (id <<< 1) ||| 1

def maximum : Tree → Point
  | .leaf p => p
  | .branch _ _ l r => if rightmost false true then maximum r else maximum l

structure Focus where
  reference : Coordinate
  subtree : Tree
  deriving DecidableEq

structure Step where
  source : Focus
  level : Nat
  dir : Bool
  before : Tree

structure Trip where
  found : Point
  last : Coordinate
  path : List Step

def push (s : Step) (w : Trip) : Trip := {w with path := s :: w.path}

-- Step.source retains the reference *before* following this bit.
def visit (q : Nat) (here : Coordinate) : Tree → Trip
  | .leaf p => ⟨p, here, []⟩
  | .branch id i l r =>
    let dir := turn q i
    let next := child id dir
    let rest := if dir then visit q next r else visit q next l
    push ⟨⟨here, .branch id i l r⟩, i, dir, earlier l r⟩ rest

def focus (w : Trip) (d : Nat) : Focus :=
  (((w.path.dropWhile (fun s => advance s.level d)).head?).map Step.source).getD
    ⟨w.last, .leaf w.found⟩

def previous (path : List Step) : Option Point :=
  (path.reverse.find? (fun s => !skip s.dir)).map (fun s => maximum s.before)

def candidate (w : Trip) (d : Nat) (useMax : Bool) : Option Point :=
  if useMax then some (maximum (focus w d).subtree)
  else previous (w.path.takeWhile (fun s => advance s.level d))

-- lowLeaf stops immediately on an exact match. below then walks the
-- same stable path again and uses the last right turn of the entire path.
def splitAt (q : Nat) (w : Trip) := scan q w.found.key 0 width

def lowLeaf (q : Nat) (w : Trip) :=
  let d := splitAt q w
  if spent w.found.key q then none
  else some (candidate w d (fromSubtree (turn q d)), focus w d)

def below (q : Nat) (w : Trip) :=
  if repeatWalk (spent w.found.key q) then previous w.path
  else ((lowLeaf q w).bind Prod.fst)

theorem traceHead (s : Step) (w : Trip) (d : Nat) :
    focus (push s w) d = if s.level < d then focus w d else s.source := by
  by_cases h : s.level < d <;> simp [focus, push, advance, h]

theorem lastTurn (s : Step) (path : List Step) :
    previous (s :: path) =
      (previous path).or (if s.dir then some (maximum s.before) else none) := by
  unfold previous
  rw [List.reverse_cons, List.find?_append]
  cases h : path.reverse.find? (fun s => !skip s.dir) <;>
    cases dir : s.dir <;> simp [skip, dir, Option.or]

theorem descend (s : Step) (w : Trip) (d : Nat) (take : Bool) (h : s.level < d) :
    candidate (push s w) d take = (candidate w d take).or
      (if s.dir then some (maximum s.before) else none) := by
  rw [candidate, traceHead, if_pos h]
  cases take
  · simp [candidate, push, advance, h, lastTurn]
  · rfl

theorem stop (s : Step) (w : Trip) (d : Nat) (take : Bool) (h : d ≤ s.level) :
    candidate (push s w) d take = if take then some (maximum s.source.subtree) else none := by
  rw [candidate, traceHead, if_neg (Nat.not_lt.mpr h)]
  simp [push, advance, Nat.not_lt.mpr h, previous]

theorem fullPath (w : Trip) (depth : ∀ s ∈ w.path, s.level < 256) :
    candidate w 256 false = previous w.path := by
  have h : w.path.takeWhile (fun s => advance s.level 256) = w.path := by
    generalize w.path = xs at *
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      have head := depth s (by simp)
      have rest := ih (fun e h => depth e (by simp [h]))
      simp [advance, head] at *
      exact rest
  simp [candidate, h]

#print axioms traceHead
#print axioms lastTurn
#print axioms descend
#print axioms stop
#print axioms fullPath

end Ghost.Writes.Search
