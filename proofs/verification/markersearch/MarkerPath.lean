import MarkerLayout

namespace Ghost.MarkerSearch
open Ghost.Quota

def Typed (r : Reader) := ∀ i number, r i = .stored number → number ≤ maxHeight

-- The maximum height admits every decoded uint64 block number. A failed
-- read carries the position of the error and cannot be treated as absence.
def observe : Record → Option Bool
  | .missing => some false
  | .stored _ => some true
  | .failed => none

theorem samePivot (lo hi : Nat) : pivot lo hi = middle lo hi := rfl

theorem pivotWidth (lo hi : Nat) (live : lo < hi) (legal : hi ≤ capacity) :
    lo ≤ pivot lo hi ∧ pivot lo hi < hi ∧ pivot lo hi ≤ maxPosition ∧ pivot lo hi + 1 ≤ maxHeight := by
  have mid := midpoint live
  have safe := wordSafety live legal
  rw [samePivot]
  unfold maxPosition maxHeight
  omega

theorem resultBounds (r : Reader) (fuel lo hi result : Nat) (le : lo ≤ hi)
    (ok : (search r maxHeight fuel lo hi).count = some result) :
    lo ≤ result ∧ result ≤ hi := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [search] at ok
    split at ok
    · contradiction
    · cases ok; omega
  | succ fuel ih =>
    rw [search] at ok
    split at ok
    · next live =>
      have mid := midpoint live
      dsimp only at ok
      split at ok
      · contradiction
      · have := ih lo (middle lo hi) mid.1 ok
        omega
      · split at ok
        · have := ih (middle lo hi+1) hi mid.2 ok
          omega
        · have := ih lo (middle lo hi) mid.1 ok
          omega
    · cases ok; omega

-- Seen contains the exact addresses visited in the previous successful
-- search. This invariant is restricted to the current half-open interval.
-- An answer at the right endpoint is still possible.
def Follows (r : Reader) (h : Hint) (seen : List Nat) (fuel lo hi : Nat) :=
  (previous h lo hi = true → (search r maxHeight fuel lo hi).count = some h.first) ∧
  ∀ i, lo ≤ i → i < hi →
    (i ∈ seen ↔ previous h lo hi = true ∧ i ∈ (search r maxHeight fuel lo hi).positions)

theorem initial (r : Reader) (h : Hint) (fuel cap : Nat)
    (ok : (search r maxHeight fuel 0 cap).count = some h.first) :
    Follows r h (search r maxHeight fuel 0 cap).positions fuel 0 cap := by
  have paths : previous h 0 cap = true := by
    simp [previous,(resultBounds _ _ _ _ _ (Nat.zero_le _) ok).2]
  simp [Follows,paths,ok]

theorem offPath (r : Reader) (h : Hint) (seen : List Nat) (fuel lo hi : Nat)
    (outside : previous h lo hi ≠ true)
    (disjoint : ∀ i, lo ≤ i → i < hi → i ∉ seen) : Follows r h seen fuel lo hi := by
  simpa [Follows,outside] using disjoint

-- Once paths diverge the two subintervals are disjoint. The equivalence
-- here uses only the previous query's successful return, even with holes.
theorem pathStep (r : Reader) (h : Hint) (seen : List Nat) (fuel lo hi : Nat)
    (word : Typed r) (live : lo < hi) (path : Follows r h seen (fuel+1) lo hi) :
    let i := middle lo hi
    (i ∈ seen ↔ previous h lo hi = true) ∧
    (previous h lo hi = true → observe (r i) = some (decide (i < h.first))) ∧
    Follows r h seen fuel lo i ∧ Follows r h seen fuel (i+1) hi := by
  dsimp only
  have mid := midpoint live
  obtain ⟨prior,members⟩ := path
  by_cases shared : previous h lo hi = true
  · have first := prior shared
    simp only [shared,true_and] at members
    rw [search,if_pos live] at first
    simp only [search,live,if_true] at members
    cases reply : r (middle lo hi) with
    | failed => simp [reply,add,stopped] at first
    | missing =>
      simp only [reply,add,List.mem_cons] at first members
      have left := resultBounds r fuel lo (middle lo hi) h.first mid.1 first
      have active : previous h lo (middle lo hi) = true := by simp [previous,left]
      have out : previous h (middle lo hi+1) hi ≠ true := by
        simp only [ne_eq,previous,decide_eq_true_eq]; omega
      refine ⟨by simp [shared,members _ mid.1 mid.2],?_,⟨fun _ => first,?_⟩,offPath _ _ _ _ _ _ out ?_⟩
      · simp [observe,Nat.not_lt_of_ge left.2]
      · intro i a b
        simp [members i a (by omega),active,Nat.ne_of_lt b]
      · intro i a b mem
        rcases (members i (by omega) b).mp mem with eq | visited
        · omega
        · have bound := (alwaysBounded r maxHeight fuel lo (middle lo hi)).2.2 _ visited
          omega
    | stored number =>
      have valid := word _ _ reply
      simp only [reply,valid,if_true,add,List.mem_cons] at first members
      have right := resultBounds r fuel (middle lo hi+1) hi h.first mid.2 first
      have active : previous h (middle lo hi+1) hi = true := by simp [previous,right]
      have out : previous h lo (middle lo hi) ≠ true := by
        simp only [ne_eq,previous,decide_eq_true_eq]; omega
      refine ⟨by simp [shared,members _ mid.1 mid.2],?_,offPath _ _ _ _ _ _ out ?_,⟨fun _ => first,?_⟩⟩
      · simp [observe,show middle lo hi < h.first from right.1]
      · intro i a b mem
        rcases (members i a (by omega)).mp mem with eq | visited
        · omega
        · have bound := (alwaysBounded r maxHeight fuel (middle lo hi+1) hi).2.2 _ visited
          omega
      · intro i a b
        have other : i ≠ middle lo hi := by omega
        simp [members i (by omega) b,active,other]
  · have disjoint : ∀ i, lo ≤ i → i < hi → i ∉ seen := by
      intro i a b mem
      exact shared ((members i a b).mp mem).1
    refine ⟨by simp [shared,disjoint _ mid.1 mid.2],fun early => False.elim (shared early),?_,?_⟩
    · apply offPath
      · simp only [ne_eq,previous,decide_eq_true_eq] at shared ⊢; omega
      · exact fun i a b => disjoint i a (by omega)
    · apply offPath
      · simp only [ne_eq,previous,decide_eq_true_eq] at shared ⊢; omega
      · exact fun i a b => disjoint i (by omega) b

#print axioms samePivot
#print axioms pivotWidth
#print axioms resultBounds
#print axioms initial
#print axioms offPath
#print axioms pathStep

end Ghost.MarkerSearch
