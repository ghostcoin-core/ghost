import Originals

namespace Ghost.RecoveryRoundtrip

open PathRecovery

-- Width constraints on the actual inputs. Counting every source write
-- (including no-ops) gives a sufficient upper bound on the slot index.
structure Fits (b : Base) (xs : StateFinal.Writes) : Prop where
  owner : bound 20 b.owner
  slim : bound 1 b.slim.length
  writes : bound 4 (xs.length * slotWidth)
  keys : ∀ k ∈ xs.map Prod.fst, 0 < k ∧ bound 32 k

variable {b : Base} {p : Point} {xs : StateFinal.Writes}

theorem insertSorted (k : Nat) (ks : List Nat) (ok : ks.Pairwise (· < ·)) :
    (insertKey k ks).Pairwise (· < ·) := by
  induction ks with
  | nil => simp [insertKey]
  | cons j js ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp ok
    simp only [insertKey]
    split
    next lt =>
      refine List.pairwise_cons.mpr ⟨?_,ok⟩
      intro n mem
      rcases List.mem_cons.mp mem with rfl | inside
      · exact lt
      · exact Nat.lt_trans lt (low n inside)
    next ge =>
      split
      · exact ok
      next ne =>
        refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
        intro n mem
        rcases (inserted _ _ _).mp mem with rfl | inside
        · omega
        · exact low _ inside

theorem insertCount (k : Nat) (ks : List Nat) :
    (insertKey k ks).length ≤ ks.length + 1 := by
  induction ks with
  | nil => exact Nat.le_refl 1
  | cons j js ih =>
    simp only [insertKey]
    split
    · exact Nat.le_refl _
    · split <;> simp only [List.length_cons] <;> omega

theorem sortedCount (ks : List Nat) : (sortedKeys ks).length ≤ ks.length := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    exact Nat.le_trans (insertCount k _) (Nat.succ_le_succ ih)

theorem keysSorted (b : Base) (p : Point) : (keys b p).Pairwise (· < ·) := by
  unfold keys
  generalize labels b p = ks
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact insertSorted k _ ih

theorem keysFit (r : Result b p xs) (fits : Fits b xs) (k : Nat) (hit : k ∈ keys b p) :
    0 < k ∧ bound 32 k := by
  rw [keys,sortPresent] at hit
  exact fits.keys _ (r.subset _ hit)

theorem keysCount (r : Result b p xs) : (keys b p).length ≤ xs.length := by
  exact Nat.le_trans (sortedCount _) r.size

theorem orderedSlots (b : Base) (p : Point) (ks : List Nat) (low : Nat)
    (strict : ks.Pairwise (· < ·)) (above : ∀ k ∈ ks, low < k) :
    orderedKeys low (ks.map (oldSlot b p)) := by
  induction ks generalizing low with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp strict
    exact ⟨above _ List.mem_cons_self,ih k tail head⟩

theorem wordSize (words : Words b) (v : Nat) : (blob (stored b v)).length ≤ 33 := by
  have size := (StateFinal.trimmed _ (words.width v)).1
  unfold StateFinal.width at size
  unfold blob stored StateFinal.encodeWord
  split
  · exact Nat.zero_le 33
  · simp only [Option.getD_some,StateFinal.encodeShort]
    split
    · omega
    · rw [List.length_cons]; omega

theorem slotSizeBound (words : Words b) (r : Result b p xs) (s : Slot)
    (hit : s ∈ (row b p).slots) : s.old.length ≤ 33 := by
  obtain ⟨k,inside,rfl⟩ := List.mem_map.mp hit
  rw [oldValue r.ready k inside]
  exact wordSize words _

theorem slotBytesBound (slots : List Slot) (small : ∀ s ∈ slots, s.old.length ≤ 33) :
    (slotBytes slots).length ≤ slots.length * 33 := by
  induction slots with
  | nil => exact Nat.le_refl 0
  | cons s slots ih =>
    have head := small s List.mem_cons_self
    have tail := ih (fun t hit => small t (List.mem_cons_of_mem _ hit))
    simp only [slotBytes,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem streamSizes (words : Words b) (r : Result b p xs) (fits : Fits b xs) :
    within {} (encode {} [row b p]) := by
  have count : (row b p).slots.length ≤ xs.length := by
    rw [← List.length_map (f := Slot.key),rowKeys]
    exact keysCount r
  have slots := slotBytesBound _ (slotSizeBound words r)
  have index := fits.writes
  have slim := fits.slim
  simp only [within,encode,List.append_nil,slotCount,Nat.zero_add,oldAccount r]
  unfold bound slotWidth at *
  exact ⟨by omega,by omega,by omega⟩

theorem admissible (words : Words b) (r : Result b p xs) (fits : Fits b xs) (head : Meta)
    (metadata : head.fits) : Admissible ⟨head,[row b p]⟩ := by
  refine ⟨metadata,by simp,?_,?_,streamSizes words r fits,by exact (by decide : 1 * accountWidth < 2^63)⟩
  · refine ⟨by simp,?_,trivial⟩
    exact orderedSlots b p _ 0 (keysSorted _ _) (fun k hit => (keysFit r fits k hit).1)
  · intro e hit
    obtain rfl := List.mem_singleton.mp hit
    refine ⟨fits.owner,by rw [oldAccount r]; exact fits.slim,?_⟩
    intro s mem
    have size := slotSizeBound words r s mem
    obtain ⟨k,inside,rfl⟩ := List.mem_map.mp mem
    exact ⟨(keysFit r fits _ inside).2,Nat.lt_of_le_of_lt size (by decide : 33 < 256^1)⟩

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.insertSorted
#print axioms Ghost.RecoveryRoundtrip.insertCount
#print axioms Ghost.RecoveryRoundtrip.sortedCount
#print axioms Ghost.RecoveryRoundtrip.keysSorted
#print axioms Ghost.RecoveryRoundtrip.keysFit
#print axioms Ghost.RecoveryRoundtrip.keysCount
#print axioms Ghost.RecoveryRoundtrip.orderedSlots
#print axioms Ghost.RecoveryRoundtrip.wordSize
#print axioms Ghost.RecoveryRoundtrip.slotSizeBound
#print axioms Ghost.RecoveryRoundtrip.slotBytesBound
#print axioms Ghost.RecoveryRoundtrip.streamSizes
#print axioms Ghost.RecoveryRoundtrip.admissible
