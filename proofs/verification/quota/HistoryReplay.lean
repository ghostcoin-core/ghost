import Std

namespace Ghost.Quota

-- The traversal keeps only the last hash of each range. Assume the header
-- links were checked. Model an inclusive range by its first height and
-- last minus first, so the entire word range needs no overflowing count.
structure HistoryRange where
  first : Nat
  span : Nat

def HistoryRange.rows (s : HistoryRange) : List Nat :=
  List.range' s.first (s.span + 1)

def historyWidth (n : Nat) := n / 256 + 1

-- After following k full widths down from the tip, the oldest range has
-- span r. Visit it first, followed by each full width in order.
private def parts (a r w : Nat) : Nat → List HistoryRange
  | 0 => [⟨a,r⟩]
  | k+1 => parts a r w k ++ [⟨a + r + 1 + k*w, w-1⟩]

def historyRanges (s : HistoryRange) : List HistoryRange :=
  let w := historyWidth s.span
  parts s.first (s.span % w) w (s.span / w)

private theorem pieces (a r w k : Nat) (short : r < w) :
    (parts a r w k).length = k+1 ∧
    (parts a r w k).flatMap HistoryRange.rows = List.range' a (r + k*w + 1) ∧
    ∀ b ∈ parts a r w k, a ≤ b.first ∧ b.first + b.span ≤ a + r + k*w ∧ b.span < w := by
  induction k with
  | zero => simp [parts, HistoryRange.rows, short]
  | succ k ih =>
    obtain ⟨num,rows,bound⟩ := ih
    rw [parts, Nat.succ_mul]
    refine ⟨by simp [num], ?_, ?_⟩
    · rw [List.flatMap_append, rows, List.flatMap_singleton, HistoryRange.rows]
      dsimp
      rw [show w-1+1 = w by omega, show a+r+1+k*w = a+1*(r+k*w+1) by omega,
        List.range'_append, show r+k*w+1+w = r+(k*w+w)+1 by omega]
    · intro b hb
      rcases List.mem_append.mp hb with before | last
      · have := bound b before
        omega
      · rcases List.mem_singleton.mp last with rfl
        dsimp
        omega

-- The split loop can index at most 256 endpoints. Its descending cursor
-- stays in range, and the following ascending additions fit in a word.
theorem historyBounds (s : HistoryRange) (fits : s.first + s.span < 2^64) :
    (historyRanges s).length ≤ 256 ∧
    s.span / historyWidth s.span * historyWidth s.span ≤ s.span ∧
    ∀ b ∈ historyRanges s, s.first ≤ b.first ∧ b.first + b.span < 2^64 ∧
      b.span ≤ s.span / 256 := by
  let w := historyWidth s.span
  have pos : 0 < w := Nat.succ_pos _
  obtain ⟨num,_,bound⟩ := pieces s.first _ _ (s.span / w) (Nat.mod_lt s.span pos)
  have stop := Nat.mod_add_div' s.span w
  have small : s.span / w < 256 := by
    rw [Nat.div_lt_iff_lt_mul pos]
    unfold w historyWidth
    omega
  change (parts _ _ _ _).length ≤ 256 ∧ _
  refine ⟨by rw [num]; omega, Nat.div_mul_le_self _ _, ?_⟩
  intro b hb
  obtain ⟨low,high,width⟩ := bound b hb
  change b.span < s.span / 256 + 1 at width
  exact ⟨low, by omega, by omega⟩

def historyWalk : Nat → HistoryRange → List Nat
  | 0, s => if s.span = 0 then [s.first] else []
  | d+1, s => if s.span = 0 then [s.first]
    else (historyRanges s).flatMap (historyWalk d)

private theorem walkDepth (d : Nat) (s : HistoryRange) (fits : s.first + s.span < 2^64)
    (small : s.span < 256^d) : historyWalk d s = s.rows := by
  induction d generalizing s with
  | zero =>
    have h : s.span = 0 := by simpa using small
    simp [historyWalk, HistoryRange.rows, h]
  | succ d ih =>
    by_cases h : s.span = 0
    · simp [historyWalk, HistoryRange.rows, h]
    rw [Nat.pow_succ] at small
    have changed : (historyRanges s).map (historyWalk d) =
        (historyRanges s).map HistoryRange.rows := by
      apply List.map_congr_left
      intro b hb
      obtain ⟨_,word,step⟩ := (historyBounds s fits).2.2 b hb
      exact ih b word (Nat.lt_of_le_of_lt step ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr small))
    rw [historyWalk, if_neg h, List.flatMap_def, changed, ← List.flatMap_def]
    have pos : 0 < historyWidth s.span := Nat.succ_pos _
    dsimp only [historyRanges]
    rw [(pieces s.first _ _ _ (Nat.mod_lt s.span pos)).2.1, Nat.mod_add_div']
    rfl

-- Eight endpoint arrays suffice. No height is skipped, repeated or
-- reordered, including the last height of a full word.
theorem historyOrder (s : HistoryRange) (fits : s.first + s.span < 2^64) :
    historyWalk 8 s = List.range' s.first (s.span+1) ∧ (historyWalk 8 s).Nodup := by
  have small : s.span < 256^8 := by
    rw [show (256:Nat)^8 = 2^64 by decide]
    omega
  rw [walkDepth _ s fits small]
  exact ⟨rfl, List.nodup_range'⟩

-- Model a callback by its height and whether it returned zero records.
-- The input ends at the first read failure, so the last partial run is
-- flushed there too. Writes are assumed atomic with their head.
structure HistoryItem where
  height : Nat
  empty : Bool
  deriving DecidableEq

def historyWrites (pending : List HistoryItem) : List HistoryItem → List (List HistoryItem)
  | [] => if pending = [] then [] else [pending]
  | x :: xs =>
    if x.empty then
      let next := pending ++ [x]
      if next.length = 256 then next :: historyWrites [] xs else historyWrites next xs
    else
      let tail := [x] :: historyWrites [] xs
      if pending = [] then tail else pending :: tail

def validWrite (w : List HistoryItem) : Prop :=
  0 < w.length ∧ w.length ≤ 256 ∧ (w.length = 1 ∨ ∀ x ∈ w, x.empty = true)

private theorem layout (p xs : List HistoryItem) (short : p.length < 256)
    (empty : ∀ x ∈ p, x.empty = true) :
    (historyWrites p xs).flatten = p ++ xs ∧ ∀ w ∈ historyWrites p xs, validWrite w := by
  induction xs generalizing p with
  | nil =>
    by_cases hp : p = []
    · simp [historyWrites, hp]
    have ok : validWrite p := ⟨List.length_pos_iff.mpr hp, Nat.le_of_lt short, Or.inr empty⟩
    simp [historyWrites, hp, ok]
  | cons x xs ih =>
    have fresh := ih [] (by decide) (by simp)
    have one : validWrite [x] := by simp [validWrite]
    by_cases hx : x.empty = true
    · have allEmpty : ∀ y ∈ p ++ [x], y.empty = true := by
        intro y hy
        rcases List.mem_append.mp hy with old | last
        · exact empty y old
        · rw [List.mem_singleton.mp last]
          exact hx
      by_cases full : (p ++ [x]).length = 256
      · have ok : validWrite (p ++ [x]) := ⟨by omega, by omega, Or.inr allEmpty⟩
        simp only [historyWrites, hx, if_true, full]
        simp [fresh.1, ok]
        exact fresh.2
      · have smaller : (p ++ [x]).length < 256 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at full ⊢
          omega
        have step := ih (p ++ [x]) smaller allEmpty
        simp only [historyWrites, hx, if_true, if_neg full]
        simpa using step
    · by_cases hp : p = []
      · simp [historyWrites, hp, hx, fresh.1, one]
        exact fresh.2
      have ok : validWrite p := ⟨List.length_pos_iff.mpr hp, Nat.le_of_lt short, Or.inr empty⟩
      simp [historyWrites, hx, hp, fresh.1, one, ok]
      exact fresh.2

-- An interruption may leave any prefix of whole writes. Reopening at the
-- next height recovers exactly the uncommitted suffix of the same branch.
theorem historyPrefix (rows : List HistoryItem) (done rest : List (List HistoryItem))
    (boundary : historyWrites [] rows = done ++ rest) :
    (∀ w ∈ done ++ rest, validWrite w) ∧
    rows.take done.flatten.length = done.flatten ∧
    rows.drop done.flatten.length = rest.flatten := by
  obtain ⟨same,valid⟩ := layout [] rows (by decide) (by simp)
  rw [boundary, List.flatten_append, List.nil_append] at same
  rw [boundary] at valid
  rw [← same]
  exact ⟨valid, List.take_left, List.drop_left⟩

end Ghost.Quota

#print axioms Ghost.Quota.historyBounds
#print axioms Ghost.Quota.historyOrder
#print axioms Ghost.Quota.historyPrefix
