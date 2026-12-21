import LoggedRoot

namespace Ghost.Range

def popped : Stack → Nat → Nat
  | [],_ => 0
  | (k,_)::s,h => if k = h then popped s (h+1) + 1 else 0

theorem stackCost (K : Hash) (s : Stack) (h : Nat) (x : Node) :
    popped s h + (carry K s h x).length = s.length + 1 ∧ popped s h ≤ s.length := by
  induction s generalizing h x with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons a s ih =>
    obtain ⟨k,y⟩ := a
    have cost := ih (h+1) (merge K y x)
    rw [popped,carry,List.length_cons]
    split
    · omega
    · simp

theorem incrementCost (K : Hash) (xs : List Node) (x : Node) (room : xs.length+1 < 2^64) :
    popped (build K xs) 0 < 64 ∧
    popped (build K xs) 0 + (build K (xs++[x])).length = (build K xs).length+1 := by
  have next : build K (xs++[x]) = carry K (build K xs) 0 x := by
    unfold build
    clear room
    generalize ([] : Stack) = s
    induction xs generalizing s with
    | nil => rfl
    | cons y ys ih =>
      rw [List.cons_append,appendLeaves,appendLeaves]
      exact ih _
  rw [next]
  obtain ⟨balance,bound⟩ := stackCost K (build K xs) 0 x
  have limit : xs.length < 2^64 := by omega
  obtain ⟨range,_⟩ := built K limit
  have len := (forestLayout range).2.1
  simp only [tips,List.length_reverse,List.length_map] at len
  have carryHeight : ∀ s : Stack, ∀ h, popped s h = s.length →
      size (levels s) + 2^h = 2^(s.length+h) := by
    intro s
    induction s with
    | nil => simp [levels,size]
    | cons a s ih =>
      obtain ⟨k,y⟩ := a
      intro h full
      rw [popped,List.length_cons] at full
      split at full
      · rename_i eq
        subst k
        have r := ih (h+1) (by omega)
        rw [topLevels,appendSize,size,size,Nat.add_zero,List.length_cons,
          show s.length+1+h = s.length+(h+1) by omega]
        rw [Nat.two_pow_succ] at r
        omega
      · omega
  have cap := (peakLimit xs.length 64).1
  refine ⟨?_,balance⟩
  apply Nat.lt_of_not_ge
  intro large
  have eq : (build K xs).length = 64 := by omega
  have full := carryHeight (build K xs) 0 (by omega)
  have count := (forestLayout ((stacking (appended (.empty (K := K)) xs)).1)).1
  change xs.length = size (levels (build K xs)) at count
  rw [eq,← count] at full
  omega

theorem joinsLength (K : Hash) (x : Node) (xs : List Node) :
    (joins K x xs).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => rw [joins,List.length_cons,ih,List.length_cons]

theorem allCalls {K : Hash} {xs : List Node} {root : Digest} {u : List Bytes}
    (log : RangeLog K xs root u) : u.length = 2 * xs.length := by
  obtain ⟨fits,pos,_,r,_,trees,_,rfl⟩ := log
  obtain ⟨f,len⟩ := recordedForest trees
  have count := (forestLayout f).2.1
  rw [(leafLayout K xs).1] at len
  have peakCount : (bagFrames K xs.length r).length = r.length := by
    cases r with
    | nil => exact (nonempty pos fits (List.eq_nil_of_length_eq_zero count.symm)).elim
    | cons z zs => rw [bagFrames,bagInputs,List.length_cons,joinsLength,List.length_cons]
  rw [List.length_append,peakCount,List.length_append,tags,List.length_map]
  omega

end Ghost.Range

#print axioms Ghost.Range.stackCost
#print axioms Ghost.Range.incrementCost
#print axioms Ghost.Range.joinsLength
#print axioms Ghost.Range.allCalls
