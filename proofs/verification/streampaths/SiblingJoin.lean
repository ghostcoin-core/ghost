import ExtractedStream

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

abbrev Offsets := Nat → Nat

def store (f : Offsets) (l x : Nat) : Offsets :=
  fun j => if j = l then x else f j

structure Node where
  hash : Digest
  first : Nat

def combine (K : Hash) (tag : List Nat) (l : Nat) (a b : Node) : Node :=
  ⟨join K tag l a.hash b.hash, keepStart a.first b.first⟩

-- A pointwise description of the two consecutive mutable slices.
structure Write where
  level : Nat
  left : Node
  right : Node

def Write.put (w : Write) (i : Nat) (path : Layer) :=
  patch path w.level (sibling w.left.hash w.right.hash (path w.level) i w.left.first w.right.first)

def update (i : Nat) (path : Layer) : List Write → Layer
  | [] => path
  | edit :: rest => update i (edit.put i path) rest

def Ordered (q : Nat) (work : List Write) :=
  ∀ w ∈ work, w.left.first ≤ w.right.first ∧ w.right.first ≤ q

def Bounded (first : Offsets) (q : Nat) := ∀ j, first j ≤ q

theorem joinRanges (w : Write) (i : Nat) (path : Layer) :
    w.put i path w.level =
      if w.right.first ≤ i then w.left.hash
      else if w.left.first ≤ i then w.right.hash else path w.level := by
  simp only [Write.put,patch,ite_true,sibling]
  split <;> simp_all

theorem writeElsewhere (w : Write) (i : Nat) (path : Layer) {j} (other : j ≠ w.level) :
    w.put i path j = path j := by
  simp [Write.put,patch,other]

theorem updateBelow (i : Nat) (path : Layer) (work : List Write) (j : Nat)
    (lo : ∀ w ∈ work, j < w.level) : update i path work j = path j := by
  induction work generalizing path with
  | nil => rfl
  | cons w ws ih =>
    rw [update,ih _ (fun w h => lo w (by simp [h]))]
    exact writeElsewhere _ _ _ (Nat.ne_of_lt (lo _ (by simp)))

-- At height l the quotient n counts the completed children. The boundary
-- for an occupied slot is the start of child n-1. The terminal bit names
-- the completed root. Unoccupied offsets have no read obligation.
def Marks (first : Offsets) (i : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, l, n, _ => n = 1 → first l ≤ i
  | h+1, l, n, p =>
    (n % 2 = 1 → (first l ≤ i ↔ n-1 ≤ p)) ∧ Marks first i h (l+1) (n/2) (p/2)

-- Siblings below completed pairs are already fixed. Material above the
-- edge can be arbitrary, including bytes from a previously frozen path.
def Partial (K : Hash) (tag : List Nat) (path : Layer) : Nat → Nat → Nat → Nat → Layer → Prop
  | 0, _, _, _, _ => True
  | h+1, l, n, p, a =>
    (p/2 < n/2 → path l = a (adjacent p)) ∧
    Partial K tag path h (l+1) (n/2) (p/2) (pairs K tag l a)

def Finished (K : Hash) (tag : List Nat) (path : Layer) : Nat → Nat → Nat → Layer → Prop
  | 0, _, _, _ => True
  | h+1, l, p, a =>
    path l = a (adjacent p) ∧ Finished K tag path h (l+1) (p/2) (pairs K tag l a)

variable {K : Hash} {tag : List Nat} {a b path other : Layer} {l h n p i q : Nat}
  {first after : Offsets}

theorem adjacentBefore (past : p/2 < n/2) : adjacent p < n := by
  unfold adjacent
  split <;> omega

theorem oldMarks (s : Marks first i h l n p)
    (same : ∀ j ≥ l, first j = after j) : Marks after i h l n p := by
  induction h generalizing l n p with
  | zero => rw [Marks,← same l (by omega)]; exact s
  | succ h ih =>
    rw [Marks] at s ⊢
    exact ⟨by rw [← same l (by omega)]; exact s.1,
      ih s.2 (fun j hj => same j (by omega))⟩

theorem oldPartial (s : Partial K tag path h l n p a)
    (same : ∀ j ≥ l, path j = other j) (earlier : ∀ j < n, a j = b j) :
    Partial K tag other h l n p b := by
  induction h generalizing l n p a b with
  | zero => trivial
  | succ h ih =>
    rw [Partial] at s ⊢
    constructor
    · intro past
      rw [← same _ (by omega),s.1 past,earlier _ (adjacentBefore past)]
    · refine ih s.2 (fun j hj => same j (by omega)) ?_
      intro j hj
      simp only [pairs,earlier (2*j) (by omega),earlier (2*j+1) (by omega)]

theorem newMark (bounded : Bounded first q) (h l n) : Marks first q h l n n := by
  induction h generalizing l n with
  | zero => exact fun _ => bounded _
  | succ h ih =>
    rw [Marks]
    exact ⟨fun _ => iff_of_true (bounded _) (by omega), ih _ _⟩

theorem noEarlier (K tag path h l n a) : Partial K tag path h l n n a := by
  induction h generalizing l n a with
  | zero => trivial
  | succ h ih => exact ⟨fun bad => by omega, ih _ _ _⟩

theorem ready (finished : Finished K tag path h l p a) (n) :
    Partial K tag path h l n p a := by
  induction h generalizing l p a n with
  | zero => trivial
  | succ h ih => exact ⟨fun _ => finished.1, ih finished.2 _⟩

theorem filled (partialPath : Partial K tag path h l (2^h) p a) (inside : p < 2^h) :
    Finished K tag path h l p a := by
  induction h generalizing l p a with
  | zero => trivial
  | succ h ih =>
    rw [Partial,Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)] at partialPath
    rw [Nat.pow_succ] at inside
    exact ⟨partialPath.1 (by omega),ih partialPath.2 (by omega)⟩

-- Both carry and fold encounter an odd boundary with a complete left
-- child. Earlier pairs retain their paths. The final pair receives the
-- opposite child at exactly this level.
theorem writeOdd (bit : n % 2 = 1) (inside : p ≤ n) {left right : Node}
    (lh : left.hash = a (n-1)) (rh : right.hash = a n)
    (leftAt : left.first ≤ i ↔ n-1 ≤ p) (rightAt : right.first ≤ i ↔ n ≤ p)
    (past : p/2 < n/2 → path l = a (adjacent p)) :
    (Write.mk l left right).put i path l = a (adjacent p) := by
  rw [joinRanges]
  simp only [leftAt,rightAt,lh,rh]
  split
  · rw [adjacent,if_pos (by omega),show p-1 = n-1 by omega]
  · split
    · rw [adjacent,if_neg (by omega),show p+1 = n by omega]
    · exact past (by omega)

theorem writeEven (bit : n % 2 ≠ 1) (inside : p ≤ n) {left right : Node}
    (lh : left.hash = a n) (rh : right.hash = a (n+1))
    (leftAt : left.first ≤ i ↔ n ≤ p) (rightAt : i < right.first)
    (past : p/2 < n/2 → path l = a (adjacent p)) :
    (Write.mk l left right).put i path l = a (adjacent p) := by
  rw [joinRanges]
  simp only [leftAt,Nat.not_le.mpr rightAt,if_false,lh,rh]
  split
  · rw [adjacent,if_neg (by omega),show p = n by omega]
  · exact past (by omega)

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.joinRanges
#print axioms Ghost.StreamPaths.writeElsewhere
#print axioms Ghost.StreamPaths.updateBelow
#print axioms Ghost.StreamPaths.adjacentBefore
#print axioms Ghost.StreamPaths.oldMarks
#print axioms Ghost.StreamPaths.oldPartial
#print axioms Ghost.StreamPaths.newMark
#print axioms Ghost.StreamPaths.noEarlier
#print axioms Ghost.StreamPaths.ready
#print axioms Ghost.StreamPaths.filled
#print axioms Ghost.StreamPaths.writeOdd
#print axioms Ghost.StreamPaths.writeEven
