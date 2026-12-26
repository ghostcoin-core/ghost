import ReceiptKeys

namespace Ghost.ReceiptTrie

-- The nonzero u64 leading-zero count is 63 - floor(log₂ i).
def skipped (i : Nat) := (63 - i.log2) / 8

theorem keptWidth {i} (pos : i ≠ 0) (bound : i < 2^64) :
    skipped i + positionWidth i = 8 := by
  have w := widthBounds bound
  have top : i.log2 < 8 * positionWidth i := by
    rw [Nat.log2_lt pos, Nat.pow_mul]
    exact w.2.2.1
  have bottom : 8 * (positionWidth i - 1) ≤ i.log2 := by
    by_cases tiny : positionWidth i = 1
    · simp [tiny]
    change i.log2 ≥ 8 * (positionWidth i - 1)
    have low := w.2.2.2 (by omega : 1 < positionWidth i)
    have no : ¬i.log2 < 8 * (positionWidth i - 1) := by
      rw [Nat.log2_lt pos, Nat.pow_mul]
      exact Nat.not_lt.mpr low
    omega
  unfold skipped
  omega

theorem tailBytes {i} (pos : i ≠ 0) (bound : i < 2^64) :
    (fixed 8 i).drop (skipped i) = fixed (positionWidth i) i := by
  have w := keptWidth pos bound
  unfold fixed
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_ofFn]
    omega
  intro n _ _
  rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  dsimp [digit]
  rw [show 8 - 1 - (skipped i + n) = positionWidth i - 1 - n by omega]

def indexKey (i : Nat) :=
  let tail := (fixed 8 i).drop (skipped i)
  digits (if i = 0 then [128] else if i ≤ 127 then [i] else (128 + tail.length) :: tail)

theorem clientKey {i} (bound : i < 2^64) : indexKey i = key i := by
  unfold indexKey key encodePosition
  by_cases zero : i = 0
  · simp [zero]
  simp only [tailBytes zero bound, show i ≤ 127 ↔ i < 128 by omega]
  simp [fixed]

def zeroRank (n : Nat) := min (n - 1) 127

def slot (n r : Nat) :=
  if r < zeroRank n then r + 1 else if r = zeroRank n then 0 else r

def rank (n i : Nat) :=
  if i = 0 then zeroRank n else if i ≤ 127 then i - 1 else i

theorem slotBounds {n r} (hr : r < n) : slot n r < n ∧ rank n (slot n r) = r := by
  unfold slot rank zeroRank
  repeat' first | split | omega

theorem rankBounds {n i} (hi : i < n) : rank n i < n ∧ slot n (rank n i) = i := by
  unfold slot rank zeroRank
  repeat' first | split | omega

theorem canonicalOrder {n r s} (limits : n ≤ 2^64) (lt : r < s) (hs : s < n) :
    Before (key (slot n r)) (key (slot n s)) := by
  have hr := (slotBounds (Nat.lt_trans lt hs)).1
  have he := (slotBounds hs).1
  have a := widthBounds (Nat.lt_of_lt_of_le hr limits)
  have b := widthBounds (Nat.lt_of_lt_of_le he limits)
  have order : (1 ≤ slot n r ∧ slot n r ≤ 127 ∧ (slot n r < slot n s ∨ slot n s = 0)) ∨
      (slot n r = 0 ∧ 128 ≤ slot n s) ∨
      (128 ≤ slot n r ∧ slot n r < slot n s) := by
    unfold slot zeroRank
    repeat' first | split | omega
  apply digitOrder
  unfold encodePosition
  repeat' split
  all_goals first | omega | exact Before.head (by omega) | skip
  have increase : slot n r < slot n s := by omega
  have m := widthMono (Nat.le_of_lt increase) (Nat.lt_of_lt_of_le he limits)
  by_cases same : positionWidth (slot n r) = positionWidth (slot n s)
  · rw [same]
    exact .next (fixedBefore increase b.2.2.1)
  · exact .head (by omega)

def visits (n : Nat) := (List.range n).map (slot n)

theorem sorted (n : Nat) (bounds : n ≤ 2^64) :
    ((visits n).map key).Pairwise Before := by
  rw [visits, List.map_map, List.pairwise_iff_getElem]
  intro r s _ hs lt
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  exact canonicalOrder bounds lt (by simpa using hs)

private theorem splitRange {n z : Nat} (h : z < n) :
    List.range n = List.range z ++ z :: List.range' (z + 1) (n - z - 1) := by
  have eq : List.range (z + (n-z)) = List.range n := by rw [Nat.add_sub_of_le (by omega)]
  rw [← eq, List.range_add, ← List.range'_eq_map_range]
  rw [show n - z = n - z - 1 + 1 by omega] at *
  simp [List.range'_succ]

theorem visitSplit {n} (pos : 0 < n) :
    visits n = List.range' 1 (zeroRank n) ++ 0 :: List.range' (zeroRank n + 1) (n - zeroRank n - 1) := by
  have z : zeroRank n < n := by unfold zeroRank; omega
  rw [visits, splitRange z, List.map_append, List.map_cons]
  have centre : slot n (zeroRank n) = 0 := by simp [slot]
  rw [centre, List.range'_eq_map_range (s := 1)]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp [slot, hi, Nat.add_comm]
  · apply congrArg (List.cons 0)
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro i hi
    obtain ⟨k, _, e⟩ := List.mem_range'.mp hi
    simp only [Nat.one_mul] at e
    simp [slot, show ¬ i < zeroRank n by omega, show i ≠ zeroRank n by omega]

private theorem afterFirst {n} (pos : 0 < n) :
    0 :: (List.range' 1 (zeroRank n) ++ List.range' (zeroRank n + 1) (n - zeroRank n - 1)) =
      List.range n := by
  have z : zeroRank n < n := by unfold zeroRank; omega
  rw [show zeroRank n + 1 = 1 + 1 * zeroRank n by omega, List.range'_append,
    show zeroRank n + (n - zeroRank n - 1) = n - 1 by omega]
  conv => rhs; rw [List.range_eq_range', show n = n - 1 + 1 by omega, List.range'_succ]

theorem visitsAll (n : Nat) : (visits n).Perm (List.range n) := by
  cases n with
  | zero => simp [visits]
  | succ n =>
    have pos := Nat.succ_pos n
    rw [visitSplit pos]
    exact List.perm_middle.trans (List.Perm.of_eq (afterFirst pos))

def adapters (n : Nat) := if n = 0 then [] else 0 :: (visits n).filter (· != 0)

theorem adaptersOnce (n : Nat) : adapters n = List.range n := by
  by_cases h : n = 0
  · simp [adapters, h]
  have pos : 0 < n := by omega
  have keep (s len : Nat) (p : 0 < s) : (List.range' s len).filter (· != 0) = List.range' s len := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨_, _, e⟩ := List.mem_range'.mp hi
    simp [show i ≠ 0 by omega]
  simp only [adapters, if_neg h, visitSplit pos, List.filter_append, List.filter_cons,
    keep 1 _ (by decide), keep (zeroRank n + 1) _ (by omega)]
  simpa using afterFirst pos

end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.keptWidth
#print axioms Ghost.ReceiptTrie.tailBytes
#print axioms Ghost.ReceiptTrie.clientKey
#print axioms Ghost.ReceiptTrie.slotBounds
#print axioms Ghost.ReceiptTrie.rankBounds
#print axioms Ghost.ReceiptTrie.canonicalOrder
#print axioms Ghost.ReceiptTrie.sorted
#print axioms Ghost.ReceiptTrie.visitSplit
#print axioms Ghost.ReceiptTrie.visitsAll
#print axioms Ghost.ReceiptTrie.adaptersOnce
