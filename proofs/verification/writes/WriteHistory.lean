import StorageFrames

namespace Ghost.Writes
open Spend

/-- Selected storage effects. A restored scope publishes neither
    tentative markers nor uncommitted writes, at any nesting depth. -/
inductive Trace (p : Slot) : Store → List Spend → Store → Prop where
  | raw {s t} (x : Spend) (guard : markSpent s x.slot = some t) : Trace p s [x] t
  | edit (s) {xs : List Write} (ok : ∀ w ∈ xs, separate p w) :
      Trace p s [] (xs.foldl Write.apply s)
  | scope {s xs t} (tentative : Trace p s xs t) : Trace p s [] s
  | join {s xs t ys u} (first : Trace p s xs t) (second : Trace p t ys u) :
      Trace p s (xs ++ ys) u

variable {p : Slot} {s t u : Store} {xs ys : List Spend}

theorem refused (p s) : Trace p s [] s := .edit s (xs := []) (by simp)

theorem vmSegment {edits : List Write}
    (calls : ∀ w ∈ edits, Executed w) (s p) : Trace p s [] (edits.foldl Write.apply s) := by
  apply Trace.edit
  intro w mem
  obtain ⟨_,_,_,trace,wrote⟩ := calls w mem
  exact frameWrite trace wrote p

theorem exactCount (watch : reserved p.1) (trace : Trace p s xs t) :
    used s p + (xs.map Spend.slot).count p = used t p := by
  induction trace with
  | @raw s t x ok =>
    have one : run s [.attempt x] = (t,[x]) := by
      simp [run,step,ok]
    have eq := accounting s [.attempt x] p
    rw [one] at eq
    exact eq
  | @edit s edits ok =>
    simp only [List.map_nil,List.count_nil,Nat.add_zero,used,manyWrites watch ok]
  | scope => simp
  | join _ _ ih jh =>
    rw [List.map_append,List.count_append,←Nat.add_assoc,ih,jh]

theorem exactWord (watch : reserved p.1) (trace : Trace p s xs t) :
    t p = if p ∈ xs.map Spend.slot then 1 else s p := by
  induction trace with
  | @raw s t x ok =>
    unfold markSpent at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    simp
  | edit _ ok => simpa using manyWrites watch ok _
  | scope => simp
  | join _ _ ih jh =>
    simp only [jh,ih,List.map_append,List.mem_append]
    split <;> grind

theorem occupiedWord (watch : reserved p.1) (trace : Trace p s xs t)
    (charged : p ∈ xs.map Spend.slot) : t p = 1 := by
  rw [exactWord watch trace,if_pos charged]

theorem monotone (watch : reserved p.1) (trace : Trace p s xs t) :
    used s p ≤ used t p := by
  rw [←exactCount watch trace]
  exact Nat.le_add_right _ _

theorem once (watch : reserved p.1) (trace : Trace p s xs t) :
    used s p + (xs.map Spend.slot).count p ≤ 1 := by
  rw [exactCount watch trace]
  unfold used
  split <;> decide

theorem unchanged (watch : reserved p.1) (trace : Trace p s xs t)
    (prior : s p ≠ 0) : t p = s p ∧ p ∉ xs.map Spend.slot := by
  have bound := once watch trace
  simp only [used,if_neg prior] at bound
  have none : p ∉ xs.map Spend.slot := by
    intro mem
    have pos := List.count_pos_iff.mpr mem
    omega
  exact ⟨by rw [exactWord watch trace,if_neg none],none⟩

theorem retained (watch : reserved p.1) (h : Trace p s xs t) (k : Trace p t ys u)
    (first : p ∈ xs.map Spend.slot) : u p = 1 ∧ p ∉ ys.map Spend.slot := by
  have word := occupiedWord watch h first
  obtain ⟨same,none⟩ := unchanged watch k (by rw [word]; decide)
  exact ⟨same.trans word,none⟩

theorem everyMarker (all : ∀ p ∈ xs.map Spend.slot, Trace p s xs t) :
    (xs.map Spend.slot).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  by_cases mem : q ∈ xs.map Spend.slot
  · have history := all q mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    have bound := once (projected x) history
    omega
  rw [List.count_eq_zero.mpr mem]
  decide

end Ghost.Writes

#print axioms Ghost.Writes.refused
#print axioms Ghost.Writes.vmSegment
#print axioms Ghost.Writes.exactCount
#print axioms Ghost.Writes.exactWord
#print axioms Ghost.Writes.occupiedWord
#print axioms Ghost.Writes.monotone
#print axioms Ghost.Writes.once
#print axioms Ghost.Writes.unchanged
#print axioms Ghost.Writes.retained
#print axioms Ghost.Writes.everyMarker
