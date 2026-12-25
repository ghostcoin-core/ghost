import Fork
import HistoryReplay

namespace Ghost.History

open Ghost.Quota

def follow (parent : Block → Nat) : Nat → Block → Block
  | 0, tip => tip
  | n + 1, tip => follow parent n ⟨backHeight tip.number, parent tip⟩

theorem followsLinks {parent : Block → Nat} {x : Branch} {a h d : Nat}
    (links : Linked parent x a) (start : h ≤ a) (fits : d ≤ h) :
    follow parent d (block x h) = block x (h - d) := by
  induction d generalizing h with
  | zero => simp [follow]
  | succ d ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [follow, links h (by omega)]
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (h := h) (by omega) (by omega)

private theorem plusSteps (parent : Block → Nat) (tip : Block) (m n : Nat) :
    follow parent (m + n) tip = follow parent n (follow parent m tip) := by
  induction m generalizing tip with
  | zero => simp [follow]
  | succ m ih => rw [Nat.succ_add, follow, follow, ih]

-- ends[i] is stored after the descending loop has run splits - i times.
def endpoint (parent : Block → Nat) (tip : Block) (span i : Nat) : Block :=
  follow parent ((splits span - i) * width span) tip

theorem newestEnd (parent : Block → Nat) (tip : Block) (span : Nat) :
    endpoint parent tip span (splits span) = tip := by simp [endpoint, follow]

theorem previousEnd (parent : Block → Nat) (tip : Block) (span i : Nat)
    (more : i < splits span) :
    endpoint parent tip span i = follow parent (width span) (endpoint parent tip span (i+1)) := by
  unfold endpoint
  rw [show splits span - i = splits span - (i + 1) + 1 by omega, Nat.succ_mul, plusSteps]

def endNumber (first span i : Nat) : Nat :=
  first + span % width span + i * width span

theorem storedEnd {parent : Block → Nat} {x : Branch} {first span i : Nat}
    (links : Linked parent x (first + span)) (valid : i ≤ splits span) :
    i < window ∧ (splits span - i) * width span ≤ span ∧
    endpoint parent (block x (first + span)) span i = block x (endNumber first span i) := by
  have pos : 0 < width span := Nat.succ_pos _
  have count : splits span < window := by
    unfold splits
    rw [Nat.div_lt_iff_lt_mul pos]
    unfold width window
    omega
  have div : span % width span + splits span * width span = span := Nat.mod_add_div' _ _
  have sub := Nat.mul_le_mul_right (width span) valid
  have bounded : (splits span - i) * width span ≤ span := by rw [Nat.sub_mul]; omega
  refine ⟨by omega, bounded, ?_⟩
  unfold endpoint endNumber
  rw [followsLinks links (Nat.le_refl _) (by omega), Nat.sub_mul]
  congr 1
  omega

-- Updating first and then tip between children is safe even at 2^64 - 1.
theorem forwardBounds (first span i : Nat) (fits : first + span < 2^64)
    (more : i < splits span) :
    let prev := endNumber first span i
    let last := endNumber first span (i+1)
    nextEnd prev (width span) = last ∧ nextFirst prev ≤ last ∧
    last ≤ first + span ∧ last < 2^64 ∧ last - nextFirst prev = span / window := by
  have div : span % width span + splits span * width span = span := Nat.mod_add_div' _ _
  have step := Nat.mul_le_mul_right (width span) more
  rw [Nat.succ_mul] at step
  dsimp only [endNumber, nextEnd, nextFirst]
  rw [Nat.succ_mul]
  unfold width at *
  have := Nat.zero_le (span / window)
  omega

-- "count" is a mathematical length. No Go loop computes tip + 1 at the last height.
def branch (x : Branch) (count : Nat) := (List.range count).map (block x)

def visit (x : Branch) (first span : Nat) :=
  (historyWalk 8 ⟨first, span⟩).map (block x)

-- Compose with the existing quota proof of ordered, non-repeating heights.
theorem walkAppends (x : Branch) (first span : Nat) (fits : first + span < 2^64) :
    branch x first ++ visit x first span = branch x (first + span + 1) ∧
    (visit x first span).map Block.number = List.range' first (span + 1) ∧
    ((visit x first span).map Block.number).Nodup := by
  have order := (historyOrder ⟨first, span⟩ fits).1
  unfold branch visit
  rw [order, List.map_map, ← List.map_append, List.range_eq_range', List.range_eq_range']
  have join : List.range' 0 first ++ List.range' first (span + 1) =
      List.range' 0 (first + span + 1) := by
    simpa only [Nat.one_mul, Nat.zero_add, Nat.add_assoc] using
      (List.range'_append (s := 0) (m := first) (n := span + 1) (step := 1))
  rw [join]
  simp [Function.comp_def, block, List.nodup_range']

theorem checkedWidth (s : HistoryRange) (fits : s.first + s.span < 2^64) :
    width s.span = historyWidth s.span ∧
    (historyRanges s).length ≤ window ∧
    ∀ child ∈ historyRanges s, s.first ≤ child.first ∧ child.first + child.span < 2^64 ∧
      child.span ≤ s.span / window := by
  have bound := historyBounds s fits
  exact ⟨rfl, bound.1, bound.2.2⟩

end Ghost.History

#print axioms Ghost.History.followsLinks
#print axioms Ghost.History.newestEnd
#print axioms Ghost.History.previousEnd
#print axioms Ghost.History.storedEnd
#print axioms Ghost.History.forwardBounds
#print axioms Ghost.History.walkAppends
#print axioms Ghost.History.checkedWidth
