import EraLayout

namespace Ghost.EraArchive

-- A chunk contains exactly the offsets admitted by writeEra. Fuel is
-- for induction only. One unit per remaining height always suffices.
def chunk (i last step : Nat) : List Nat :=
  List.range' i (min step (last - i + 1))

def windows (last step : Nat) : Nat → Nat → List (List Nat)
  | _, 0 => []
  | i, fuel+1 =>
    chunk i last step :: (if finish i last step then [] else windows last step (i+step) fuel)

def reexport (i last step : Nat) := windows last step i (last - i + 1)

theorem boundedHead (active snap last : Nat) :
    lastHeight active snap last ≤ last ∧ lastHeight active snap last ≤ max active snap := by
  unfold lastHeight
  omega

theorem snapAhead (active snap last : Nat) (h : active ≤ snap) (k : snap ≤ last) :
    lastHeight active snap last = snap := by unfold lastHeight; omega

theorem admitted (i last step j : Nat) :
    emitOffset i last step j ↔ j < (chunk i last step).length := by
  rw [emitOffset, chunk, List.length_range']
  omega

theorem chunkAt (i last step j : Nat) (h : j < (chunk i last step).length) :
    (chunk i last step)[j] = i + j := by simp [chunk, List.getElem_range']

theorem noWrap (i last step j : Nat) (h : i ≤ last) (fit : last ≤ maxHeight)
    (enters : emitOffset i last step j) :
    i + j ≤ last ∧ i + j ≤ maxHeight := by
  unfold emitOffset at enters
  omega

theorem offsetWidth (i last step j : Nat) (ok : stepOK step) (enters : emitOffset i last step j) :
    j + 1 ≤ fileCap ∧ j + 1 ≤ maxHeight := by
  unfold emitOffset at enters
  unfold stepOK fileCap at ok
  unfold fileCap maxHeight
  omega

theorem permittedNext (i last step : Nat) (ok : stepOK step) (fit : last ≤ maxHeight)
    (more : ¬ finish i last step) :
    i < i + step ∧ i + step ≤ last ∧ i + step ≤ maxHeight ∧
      (i + step) / step = i / step + 1 := by
  have pos := ok.1
  unfold finish at more
  exact ⟨by omega, by omega, by omega, Nat.add_div_right _ pos⟩

theorem chunksBounded (i last step fuel : Nat) (ok : stepOK step) (fit : i ≤ last) :
    ∀ part ∈ windows last step i fuel, part ≠ [] ∧ part.length ≤ fileCap := by
  induction fuel generalizing i with
  | zero => simp [windows]
  | succ k ih =>
    obtain ⟨pos, cap⟩ := ok
    rw [windows, List.forall_mem_cons]
    unfold finish
    constructor
    · have count : (chunk i last step).length = min step (last - i + 1) := List.length_range'
      exact ⟨List.ne_nil_of_length_pos (by omega), by omega⟩
    · split
      · simp
      · exact ih _ (by omega)

theorem allHeights (i last step fuel : Nat) (ok : stepOK step) (fit : i ≤ last)
    (enough : last - i < fuel) :
    (windows last step i fuel).flatten = List.range' i (last - i + 1) := by
  have pos := ok.1
  induction fuel generalizing i with
  | zero => omega
  | succ k ih =>
    rw [windows, List.flatten_cons]
    unfold finish
    split
    · rw [List.flatten_nil, List.append_nil, chunk, Nat.min_eq_right (by omega)]
    · rw [ih _ (by omega) (by omega), chunk, Nat.min_eq_left (by omega), List.range'_append_1]
      congr 1
      omega

theorem inclusiveRange (i last step : Nat) (ok : stepOK step) (fit : i ≤ last) :
    (reexport i last step).flatten = List.range' i (last - i + 1) :=
  allHeights _ _ _ _ ok fit (by omega)

theorem uniqueHeight (i last step : Nat) (ok : stepOK step) (fit : i ≤ last) :
    (reexport i last step).flatten.Nodup := by
  rw [inclusiveRange _ _ _ ok fit]
  exact List.nodup_range'

theorem coveredHeight (i last step n : Nat) (ok : stepOK step) (fit : i ≤ last) :
    n ∈ (reexport i last step).flatten ↔ i ≤ n ∧ n ≤ last := by
  rw [inclusiveRange _ _ _ ok fit, List.mem_range'_1]
  omega

#print axioms boundedHead
#print axioms snapAhead
#print axioms admitted
#print axioms chunkAt
#print axioms noWrap
#print axioms offsetWidth
#print axioms permittedNext
#print axioms chunksBounded
#print axioms allHeights
#print axioms inclusiveRange
#print axioms uniqueHeight
#print axioms coveredHeight

end Ghost.EraArchive
