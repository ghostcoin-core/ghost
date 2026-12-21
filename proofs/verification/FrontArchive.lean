import FrontCount

namespace Ghost.Opening
namespace Frontier

-- 'Tape' is a reference history, never an input to append or head.
-- A finished tree remains in this specification after a rollover.
abbrev Tape := Nat → Layer

def recorded (t : Tape) (p : Location) := t p.tree p.position
def save (t : Tape) (p : Location) (v : Digest) : Tape :=
  fun j => if j = p.tree then patch (t j) p.position v else t j

def firstTree : Tree := ⟨0,0,0,blank⟩
def emptyTape (K : Hash) (tag : List Nat) : Tape := fun _ _ => zero K tag 0

structure Honest (K : Hash) (tag : List Nat) (s : Tree) (t : Tape) : Prop where
  active : Correct K tag nodeDepth s.count s.front (t s.number)
  future : ∀ j > s.number, ∀ i, t j i = zero K tag 0

variable {K : Hash} {tag : List Nat} {s : Tree} {t : Tape} {v : Digest} {height : Nat}

theorem initialTape (K tag) : Honest K tag firstTree (emptyTape K tag) :=
  ⟨⟨Nat.zero_le _,start _ _ _ _ _ _,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩

theorem storeHere (t p v) : recorded (save t p v) p = v := by
  simp only [recorded,save,patch,ite_true]

theorem storeEarlier (t p q v) (before : Location.global q < Location.global p) :
    recorded (save t p v) q = recorded t q := by
  unfold recorded save
  split
  next tree =>
    have pos : q.position ≠ p.position := by
      intro pos
      unfold Location.global at before
      rw [tree,pos] at before
      exact Nat.lt_irrefl _ before
    rw [patch,if_neg pos]
  · rfl

theorem tapeStep (ok : Honest K tag s t) (valid : s.accepts height v) :
    Honest K tag (s.apply K tag height v) (save t s.next v) := by
  constructor
  · simp only [Tree.apply,save,ite_true]
    by_cases full : s.count = capacity
    · rw [if_pos full,Tree.next,if_pos full]
      have clean : Correct K tag nodeDepth 0 blank (t (s.number+1)) :=
        ⟨Nat.zero_le _,start _ _ _ _ _ _,fun i _ => ok.future _ (by omega) i⟩
      exact extended clean (by decide) v
    · rw [if_neg full,Tree.next,if_neg full]
      exact extended ok.active (Nat.lt_of_le_of_ne valid.1 full) v
  · intro j later i
    have higher : s.next.tree < j := later
    have index : s.number < j := by
      rw [Tree.next] at higher
      split at higher <;> simp only at higher <;> omega
    rw [save,if_neg (Nat.ne_of_gt higher),ok.future _ index]

theorem newlyAdded (ok : Honest K tag s t) (valid : s.accepts height v) :
    let a := save t s.next v s.next.tree
    let p := proof K tag a s.next.position
    p.pos nodeDepth = s.next.position ∧
    p.fold K tag v nodeDepth = (s.apply K tag height v).head K tag := by
  have step := tapeStep ok valid
  have path := authenticated step.active (legal valid).2.1
  have leaf : save t s.next v (s.apply K tag height v).number s.next.position = v :=
    storeHere t s.next v
  rw [leaf] at path
  exact path

theorem headCoherent (ok : Honest K tag s t) :
    s.head K tag = levels K tag 0 (t s.number) nodeDepth 0 :=
  readRoot ok.active

end Frontier

end Ghost.Opening
#print axioms Ghost.Opening.Frontier.initialTape
#print axioms Ghost.Opening.Frontier.storeHere
#print axioms Ghost.Opening.Frontier.storeEarlier
#print axioms Ghost.Opening.Frontier.tapeStep
#print axioms Ghost.Opening.Frontier.newlyAdded
#print axioms Ghost.Opening.Frontier.headCoherent
