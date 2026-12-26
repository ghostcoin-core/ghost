import CacheInvariant

namespace Ghost.CacheCut

theorem effect (r : Row α) (low last : Nat) :
    (changeRow r low last).1 = sweepRow r low last := by rfl

-- The second take can alias the first. If so, the first had to report
-- absence too. Both tests refer to the old contents only at equal width.
theorem stopIff (r : Row α) {low last : Nat} (le : low ≤ last) :
    (changeRow r low last).2 = true ↔
    r.length = last + 1 ∧ r.slot low = none ∧ r.slot last = none := by
  by_cases width : r.length = last + 1
  · have left : low < last + 1 := by omega
    by_cases same : last = low
    · subst low
      simp [changeRow,width,Row.resize,Row.erase]
    · simp [changeRow,width,Row.resize,Row.erase,left,same]
  · simp [changeRow,width]

theorem stopUnchanged (r : Row α) {low last : Nat} (le : low ≤ last) (outside : r.truncated)
    (stop : (changeRow r low last).2 = true) : sweepRow r low last = r := by
  obtain ⟨len,l,rgt⟩ := (stopIff _ le).mp stop
  refine rowEq len.symm (fun i => ?_)
  rw [sweepAt]
  split
  · rfl
  · by_cases lo : i = low
    · rw [lo,l]
    by_cases hi : i = last
    · rw [hi,rgt]
    exact (outside i (by omega)).symm

def stepAt (c : Cache α) (low last k : Nat) :=
  changeRow (c k) (index low k) (index last k)

theorem stopParent {d old : Nat} {c : Cache α} (v : Valid d old c) {low last k : Nat}
    (le : low ≤ last) (next : k + 1 < d) (stop : (stepAt c low last k).2 = true) :
    (stepAt c low last (k+1)).2 = true := by
  have leK := indexMono le k
  obtain ⟨width,left,right⟩ := (stopIff _ leK).mp stop
  have high : index old k = index last k := by
    rw [v.width k (by omega)] at width
    omega
  apply (stopIff _ (indexMono le (k+1))).mpr
  refine ⟨?_,?_,?_⟩
  · rw [v.width _ next,index,index,high]
  · exact v.support _ _ next (by omega) left
  · exact v.support _ _ next (by omega) right

def active (c : Cache α) (low last : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => active c low last k && !(stepAt c low last k).2

-- Each skipped row would satisfy the same condition had the loop visited it.
theorem skippedStop {d old : Nat} {c : Cache α} (v : Valid d old c) {low last : Nat}
    (le : low ≤ last) (k : Nat) (bound : k < d) (off : active c low last k = false) :
    (stepAt c low last k).2 = true := by
  induction k with
  | zero => simp [active] at off
  | succ k ih =>
    apply stopParent v le bound
    cases a : active c low last k with
    | false => exact ih (by omega) a
    | true => simpa [active,a] using off

def cut (d : Nat) (c : Cache α) (low last : Nat) : Cache α :=
  fun k => if k < d ∧ active c low last k then (stepAt c low last k).1 else c k

def full (d : Nat) (c : Cache α) (low last : Nat) : Cache α :=
  fun k => if k < d then sweep c low last k else c k

-- Exact equality of all lengths and all Option values, not just a root.
theorem cutExact {d old : Nat} {c : Cache α} (v : Valid d old c) {low last : Nat}
    (le : low ≤ last) : cut d c low last = full d c low last := by
  funext k
  by_cases inRow : k < d
  · cases on : active c low last k with
    | true => simp [cut,full,inRow,on,stepAt,effect,sweep]
    | false =>
      have stop := skippedStop v le k inRow on
      have clean := stopUnchanged (c k) (indexMono le k) (v.outside k inRow) stop
      simp [cut,full,inRow,on,sweep,clean]
  · simp [cut,full,inRow]

theorem fullValid {d last : Nat} {c : Cache α} (low : Nat)
    (v : Valid d last (sweep c low last)) : Valid d last (full d c low last) := by
  refine ⟨fun k hk => ?_,fun k hk => ?_,?_⟩
  · simpa [full,hk] using v.width k hk
  · simpa [full,hk] using v.outside k hk
  · intro k i hk hi
    have earlier : k < d := by omega
    simpa [full,hk,earlier] using v.support k i hk hi

theorem cutValid {d old : Nat} {c : Cache α} (v : Valid d old c) {low last : Nat}
    (le : low ≤ last) (bound : last ≤ old + 1) : Valid d last (cut d c low last) := by
  rw [cutExact v le]
  exact fullValid _ (sweepValid v bound _)

theorem bulkValid (d last : Nat) : Valid d last (cut d (cold α) 0 last) := by
  rw [cutExact (newValid d) (Nat.zero_le last)]
  exact fullValid _ (coldBulk _ _ _)

#print axioms effect
#print axioms stopIff
#print axioms stopUnchanged
#print axioms stopParent
#print axioms skippedStop
#print axioms cutExact
#print axioms fullValid
#print axioms cutValid
#print axioms bulkValid

end Ghost.CacheCut
