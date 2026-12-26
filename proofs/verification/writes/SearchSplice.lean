import SearchNeighbor

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

def join (e : Point) (d : Nat) (t : Tree) :=
  if turn e.key d then Tree.branch e.pos d t (.leaf e)
  else Tree.branch e.pos d (.leaf e) t

-- Replay the strict prefix of the search. Replace the one reference at
-- its end by the new node, preserving the complete displaced subtree.
def splice (e : Point) (d : Nat) : Tree → Tree
  | .leaf p => join e d (.leaf p)
  | .branch id i l r =>
    if advance i d then
      if turn e.key i then .branch id i l (splice e d r)
      else .branch id i (splice e d l) r
    else join e d (.branch id i l r)

variable {floor i d : Nat} {t : Tree} {e : Point}

theorem joinMembers (e p : Point) (d : Nat) (t : Tree) :
    contains p (join e d t) ↔ p = e ∨ contains p t := by
  cases h : turn e.key d <;> simp [join, h, contains, eq_comm, or_comm]

theorem allMembers (e p : Point) (d : Nat) (t : Tree) :
    contains p (splice e d t) ↔ p = e ∨ contains p t := by
  induction t with
  | leaf => exact joinMembers _ _ _ _
  | branch id i l r ihl ihr =>
    rw [splice]
    split
    · split <;> simp [contains, ihl, ihr, or_assoc, or_left_comm]
    · exact joinMembers _ _ _ _

theorem divided (old : Sound (d+1) t) (fits : floor ≤ d) (short : d < 256)
    (range : e.key < 2^256) (pos : e.pos < 2^40)
    (all : ∀ p, contains p t → Apart e.key d p.key) :
    Sound floor (join e d t) := by
  have present := Sound.leaf (p := e) (floor := d+1) short range pos
  unfold join
  split
  next dir =>
    refine .branch fits short old present ?_ ?_ ?_
    · intro p b mem other
      cases other
      exact (all p mem).shared.symm
    · intro p mem
      have ne := (all p mem).different
      cases h : turn p.key d <;> simp_all
    · intro p mem
      cases mem
      exact dir
  next off =>
    have dir : turn e.key d = false := by simpa using off
    refine .branch fits short present old ?_ ?_ ?_
    · intro a p one mem
      cases one
      exact (all p mem).shared
    · intro p mem
      cases mem
      exact dir
    · intro p mem
      have ne := (all p mem).different
      cases h : turn p.key d <;> simp_all

theorem remainsOrdered (s : Sound floor t) (here : Coordinate) (fits : floor ≤ d)
    (range : e.key < 2^256) (pos : e.pos < 2^40)
    (apart : Apart e.key d (visit e.key here t).found.key) :
    Sound floor (splice e d t) := by
  induction s generalizing here with
  | @leaf n p _ key index =>
    apply divided (Sound.leaf apart.bound key index) fits apart.bound range pos
    intro x mem
    cases mem
    exact apart
  | @branch n id b a z le small sa sz shared lo hi ihl ihr =>
    have root : Sound n (.branch id b a z) := .branch le small sa sz shared lo hi
    simp only [splice, advance, decide_eq_true_eq]
    split
    next more =>
      have eq := fun {u : Point} (mem : contains u (.branch id b a z)) => continued root apart.shared more mem
      split
      next dir =>
        simp only [visit, dir, if_true, push] at apart
        refine .branch le small sa (ihr _ more apart) ?_ lo ?_
        · intro x y mem after
          rcases (allMembers _ _ _ _).mp after with rfl | prior
          · exact (eq (.inl mem)).symm
          · exact shared _ _ mem prior
        · intro y after
          rcases (allMembers _ _ _ _).mp after with rfl | prior
          · exact dir
          · exact hi _ prior
      next off =>
        have dir : turn e.key b = false := by simpa using off
        simp only [visit, dir, Bool.false_eq_true, if_false, push] at apart
        refine .branch le small (ihl _ more apart) sz ?_ ?_ hi
        · intro x y after mem
          rcases (allMembers _ _ _ _).mp after with rfl | prior
          · exact eq (.inr mem)
          · exact shared _ _ prior mem
        · intro x after
          rcases (allMembers _ _ _ _).mp after with rfl | prior
          · exact dir
          · exact lo _ prior
    next stop =>
      obtain ⟨lt,all⟩ := stoppedAbove root apart (Nat.le_of_not_lt stop)
      exact divided (.branch lt small sa sz shared lo hi) fits apart.bound range pos all

#print axioms joinMembers
#print axioms allMembers
#print axioms divided
#print axioms remainsOrdered

end Ghost.Writes.Search
