import PlannedWrites

namespace Ghost.Writes.Paired

variable {α : Type} (r : Rules α) (db : Slots α)

-- One write at each level of a path. The root at level d is included.
def segments (a : Nat) (vs : Nat → α) (ls : List Nat) : List (Edit α) :=
  ls.map (fun l => ((l, a >>> l), vs l))

def sequential (d a b : Nat) (x y : α) :=
  let low := path r db a x
  let next := path r (overlay db a low) b y
  segments a low (List.range (d+1)) ++ segments b next (List.range (d+1))

def separate (a b : Nat) := List.range (fork a b)
def commonLevels (d a b : Nat) := List.range' (fork a b) (d+1-fork a b)

-- In order, the low writes, the shared writes through the root, then the
-- previously buffered values of the added branch in ascending level order.
def planned (d a b : Nat) (x y : α) :=
  let p := paired r db a b x y
  segments a (fun l => (p l).1) (separate a b) ++
  segments b (fun l => (p l).2) (commonLevels d a b) ++
  segments b (fun l => (p l).2) (separate a b)

theorem levelSplit {d a b : Nat} (bound : fork a b ≤ d) :
    List.range (d+1) = separate a b ++ commonLevels d a b := by
  unfold separate commonLevels
  rw [List.range_eq_range', List.range_eq_range']
  have t := List.range'_append (s := 0) (m := fork a b) (n := d+1-fork a b) (step := 1)
  simpa only [Nat.one_mul, Nat.zero_add, Nat.add_sub_of_le (show fork a b ≤ d+1 by omega)] using t.symm

theorem sharedKeys (d a b : Nat) (f g : Nat → α) :
    keys (segments a f (commonLevels d a b)) =
    keys (segments b g (commonLevels d a b)) := by
  simp only [keys, segments, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro l hl
  obtain ⟨i, _, e⟩ := List.mem_range'.mp hl
  rw [(samePosition a b l).mp (by omega)]

theorem distinctKeys (d a b : Nat) (f : Nat → α) :
    ∀ q ∈ keys (segments b f (commonLevels d a b)),
         q ∉ keys (segments b f (separate a b)) := by
  intro q h k
  simp only [keys, segments, List.map_map, Function.comp_def, List.mem_map, separate,
    commonLevels, List.mem_range, List.mem_range'] at h k
  obtain ⟨l, ⟨i, _, he⟩, rfl⟩ := h
  obtain ⟨m, hm, eq⟩ := k
  have : m = l := congrArg Prod.fst eq
  omega

theorem plannedValues (d a b : Nat) (x y : α) :
    planned r db d a b x y =
    let lo := path r db a x
    let hi := path r (overlay db a lo) b y
    segments a lo (separate a b) ++ segments b hi (commonLevels d a b) ++
    segments b hi (separate a b) := by
  simp only [planned, addedValue]
  have low : segments a (fun l => (paired r db a b x y l).1) (separate a b) =
      segments a (path r db a x) (separate a b) := by
    apply List.map_congr_left
    intro l hl
    simp only [lowerValue r db a b x y (List.mem_range.mp hl)]
  rw [low]

theorem pathEquivalence {d a b : Nat} (ha : a < 2^d) (hb : b < 2^d) (x y : α) :
    (∀ seen, order seen (sequential r db d a b x y) = order seen (planned r db d a b x y)) ∧
    (∀ q v, value q v (sequential r db d a b x y) = value q v (planned r db d a b x y)) := by
  let lo := path r db a x
  let hi := path r (overlay db a lo) b y
  have result := moveShared (segments a lo (separate a b)) (segments a lo (commonLevels d a b))
    (segments b hi (separate a b)) (segments b hi (commonLevels d a b))
    (sharedKeys d a b lo hi) (distinctKeys d a b hi)
  rw [plannedValues]
  unfold sequential
  rw [levelSplit (within ha hb)]
  simpa only [lo, hi, segments, List.map_append, List.append_assoc] using result

theorem branchCapacity {a b : Nat} (ha : a < 2^40) (hb : b < 2^40)
    (l : Nat) (write : l < fork a b) : l < 40 :=
  Nat.lt_of_lt_of_le write (within ha hb)

-- Each level of the added path, plus the lower path strictly before the
-- fork, calls pathParent once. The separate reference calls it 2*d times.
theorem parentSavings {a b d : Nat} (ha : a < 2^d) (hb : b < 2^d) (diff : a ≠ b) :
    d + (fork a b - 1) + (d + 1 - fork a b) = 2*d ∧
    d + (fork a b - 1) < 2*d := by
  have h := within ha hb
  have pos : ¬fork a b ≤ 0 := by rw [samePosition]; exact diff
  omega

-- Both levels used by the Go loops are bounded. In particular the final
-- write at the root has the literal index zero.
theorem rootIndex {a b : Nat} (ha : a < 2^40) (hb : b < 2^40) :
    a >>> 40 = 0 ∧ b >>> 40 = 0 ∧ fork a b ≤ 40 :=
  ⟨Nat.shiftRight_eq_zero _ _ ha, Nat.shiftRight_eq_zero _ _ hb, within ha hb⟩

-- The old low slot at each level is already planned before computing its
-- parent. Looking up the *sibling* cannot read that same slot.
theorem lowRead (a l : Nat) (vs : Nat → α) :
    overlay db a vs l ((a >>> l) ^^^ 1) = db l ((a >>> l) ^^^ 1) := by
  rw [overlay, if_neg (siblingDistinct _)]

end Ghost.Writes.Paired

#print axioms Ghost.Writes.Paired.levelSplit
#print axioms Ghost.Writes.Paired.sharedKeys
#print axioms Ghost.Writes.Paired.distinctKeys
#print axioms Ghost.Writes.Paired.plannedValues
#print axioms Ghost.Writes.Paired.pathEquivalence
#print axioms Ghost.Writes.Paired.branchCapacity
#print axioms Ghost.Writes.Paired.parentSavings

#print axioms Ghost.Writes.Paired.rootIndex
#print axioms Ghost.Writes.Paired.lowRead
