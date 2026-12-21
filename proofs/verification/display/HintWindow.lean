import CurrentBlock

namespace Ghost.Display

def low (v : View) : Nat := max (v.start + 1) (v.top - 15)

def span (v : View) := v.top + 1 - low v

def candidates (v : View) :=
  ((List.range (span v)).map (fun n => low v + n)).reverse

theorem exactWindow (v : View) :
    span v = min 16 (v.top - v.start) := by
  unfold span low
  omega

theorem width (v : View) :
    (candidates v).length = min 16 (v.top - v.start) := by
  simp [candidates,exactWindow]

theorem limited (v : View) :
    (candidates v).length ≤ 16 := by rw [width]; omega

theorem inRange {v n} :
    n ∈ candidates v ↔ v.start < n ∧ n ≤ v.top ∧ v.top < n + 16 := by
  simp only [candidates,List.mem_reverse,List.mem_map,List.mem_range,span,low]
  constructor
  · rintro ⟨k,h,eq⟩
    omega
  · intro inside
    refine ⟨n - max (v.start + 1) (v.top - 15),?_,?_⟩ <;> omega

theorem newestFirst (v : View) : (candidates v).Pairwise (· > ·) := by
  unfold candidates
  rw [List.pairwise_reverse,List.pairwise_map]
  exact List.pairwise_lt_range.imp (by intro a b h; exact Nat.add_lt_add_left h _)

theorem unique (v : View) : (candidates v).Nodup :=
  (newestFirst v).imp (by intro a b h; exact Nat.ne_of_gt h)

theorem hit {v n matchAt} (found : (candidates v).find? matchAt = some n) :
    v.start < n ∧ n ≤ v.top ∧ v.top < n + 16 ∧ matchAt n = true := by
  obtain ⟨lo,hi,near⟩ := inRange.mp (List.mem_of_find?_eq_some found)
  exact ⟨lo,hi,near,List.find?_some found⟩

theorem absent {v matchAt} (miss : (candidates v).find? matchAt = none) {n}
    (later : v.start < n) (covered : n ≤ v.top) (recent : v.top < n + 16) :
    matchAt n = false := by
  have h := List.find?_eq_none.mp miss n (inRange.mpr ⟨later,covered,recent⟩)
  simpa using h

end Ghost.Display

#print axioms Ghost.Display.exactWindow
#print axioms Ghost.Display.width
#print axioms Ghost.Display.limited
#print axioms Ghost.Display.inRange
#print axioms Ghost.Display.newestFirst
#print axioms Ghost.Display.unique
#print axioms Ghost.Display.hit
#print axioms Ghost.Display.absent
