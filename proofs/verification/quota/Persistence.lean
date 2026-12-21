import RestoreGate

namespace Ghost.Quota

-- The extra writes on a clean stop of a hash-scheme full node. Offline
-- imports have no attached history. Lookup fields still require the window.
def stopCount (history lookup : Bool) (head : Nat) : Nat :=
  if !history && !lookup then 0 else head - anchor head + 1

def stopHeights (history lookup : Bool) (head : Nat) : List Nat :=
  (List.range (stopCount history lookup head)).map (anchor head + ·)

theorem stopWindow (history lookup : Bool) (head number : Nat) :
    number ∈ stopHeights history lookup head ↔
      (history = true ∨ lookup = true) ∧ anchor head ≤ number ∧ number ≤ head := by
  have first := (boundedAnchor head).1
  unfold stopHeights
  rw [← List.range'_eq_map_range, List.mem_range'_1]
  cases history <;> cases lookup <;> simp [stopCount] <;> omega

-- This includes the last increment of the loop counter, even at a maximum head.
theorem stopBound (history lookup : Bool) (head : Nat) (word : head < 2^64) :
    (stopHeights history lookup head).Nodup ∧ stopCount history lookup head ≤ interval ∧
    ∀ i < stopCount history lookup head, i + 1 < 2^64 ∧ anchor head + i < 2^64 := by
  constructor
  · unfold stopHeights
    rw [← List.range'_eq_map_range]
    exact List.nodup_range'
  · have h := boundedAnchor head
    unfold stopCount interval
    split <;> constructor
    · omega
    · intro i hi
      omega
    · omega
    · intro i hi
      omega

-- A write records a particular state root. On reopening we assume the same
-- canonical headers on this interval and successful commits of those roots.
-- States already lost before the stop cannot be recovered by this loop.
theorem importCoverage {Root : Type} (before after : Nat → Root) (kept : Root → Prop)
    (head : Nat) (stable : ∀ n, anchor head ≤ n → n ≤ head → after n = before n)
    (committed : ∀ n ∈ stopHeights false true head, kept (before n)) :
    kept (after (anchor head)) ∧
    ∀ n, anchor head < n → n ≤ head → kept (after n) := by
  have durable (n : Nat) (lo : anchor head ≤ n) (hi : n ≤ head) : kept (after n) := by
    rw [stable n lo hi]
    exact committed n ((stopWindow _ _ _ _).2 ⟨Or.inr rfl, lo, hi⟩)
  exact ⟨durable _ (Nat.le_refl _) (boundedAnchor head).1,
    fun n lo hi => durable n (Nat.le_of_lt lo) hi⟩

end Ghost.Quota

#print axioms Ghost.Quota.stopWindow
#print axioms Ghost.Quota.stopBound
#print axioms Ghost.Quota.importCoverage
