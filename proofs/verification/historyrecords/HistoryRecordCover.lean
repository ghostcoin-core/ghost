import HistoryRecordPlan

namespace Ghost.HistoryRecords

def valid (xs : List Entry) := ∀ x ∈ xs, ∃ ps, route x.header = some ps

def written : List Entry → List Output
  | [] => []
  | x::xs => emit x ((route x.header).getD []) ++ written xs

theorem exactSpace (seen : List Entry) (ok : valid seen) :
    (written seen).length = space seen := by
  induction seen with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨parts,matchLog⟩ := ok x (by simp)
    have tail := ih (fun y m => ok y (by simp [m]))
    simp [written,emit,matchLog,tail,space,(shape _ _ matchLog).1]

theorem room (g : Growth) (b : Buffer) (seen : List Entry)
    (ok : valid seen) (worth : grow (space seen) = true) :
    b.rows.length + (written seen).length ≤ (reserve g b seen).capacity := by
  simp only [reserve,worth,if_true,exactSpace seen ok]
  unfold ensure
  split
  · assumption
  · exact g.enough _ _

-- With enough space, no inner log triggers another sizing pass or a
-- change of capacity before the end of this run. The tail may fail.
theorem consumeReserved (g : Growth) (b : Buffer) (seen : List Entry) (tail : Tape)
    (ok : valid seen) (fit : b.rows.length + (written seen).length ≤ b.capacity) :
    consume g b (seen.map some ++ tail) =
      consume g ⟨b.rows ++ written seen,b.capacity⟩ tail := by
  induction seen generalizing b with
  | nil => simp [written]
  | cons x xs ih =>
    obtain ⟨parts,matchLog⟩ := ok x (by simp)
    have later : valid xs := fun y m => ok y (by simp [m])
    rw [List.map_cons,List.cons_append,consume]
    cases keep : ignored x.header with
    | true =>
      have no := ignoredOutput _ keep
      simp [written,no,emit] at fit ⊢
      exact ih b later fit
    | false =>
      have visible := (visibleOutput _ _ matchLog keep).1
      simp only [written,matchLog,Option.getD_some,List.length_append] at fit
      have positive : 0 < (emit x parts).length := by simpa [emit] using visible
      have spare : plan b.rows.length b.capacity = false := by
        simp only [plan,decide_eq_false_iff_not]; omega
      have spaceLeft : b.rows.length + (emit x parts).length ≤ b.capacity := by omega
      have next := ih ⟨b.rows ++ emit x parts,b.capacity⟩ later
        (by simp only [List.length_append]; omega)
      simp only [Bool.false_eq_true,if_false,spare,matchLog,push,ensure,if_pos spaceLeft,written,
        Option.getD_some,List.append_assoc] at next ⊢
      exact next

theorem startScan (g : Growth) (b : Buffer) (x : Entry) (xs : Tape)
    (full : plan b.rows.length b.capacity = true) (active : ignored x.header = false)
    (worth : grow (space (inspected 0 0 (some x::xs))) = true) :
    let seen := inspected 0 0 (some x::xs)
    let remaining := consume g (reserve g b seen) (some x::xs)
    consume g b (some x::xs) = {remaining with scans := seen::remaining.scans} := by
  dsimp only
  let seen := inspected 0 0 (some x::xs)
  have reserved : plan (reserve g b seen).rows.length (reserve g b seen).capacity = false := by
    have want : grow (space seen) = true := worth
    simp only [reserve,want,if_true,plan,decide_eq_false_iff_not]
    simp only [grow,decide_eq_true_eq] at want
    unfold ensure
    split
    · omega
    · have lower := g.enough b.capacity (b.rows.length + space seen)
      omega
  unfold seen at reserved
  conv => lhs; rw [consume]
  conv => rhs; simp only [consume,active,Bool.false_eq_true,if_false,reserved]
  simp only [active,Bool.false_eq_true,if_false,full,if_true]

theorem oncePerRun (g : Growth) (b : Buffer) (x : Entry) (xs : Tape)
    (full : plan b.rows.length b.capacity = true) (active : ignored x.header = false)
    (worth : grow (space (inspected 0 0 (some x::xs))) = true)
    (ok : valid (inspected 0 0 (some x::xs))) :
    let seen := inspected 0 0 (some x::xs)
    ∃ tail : Tape, seen.map some ++ tail = some x::xs ∧
      let after := consume g ⟨b.rows ++ written seen,(reserve g b seen).capacity⟩ tail
      consume g b (some x::xs) = {after with scans := seen::after.scans} := by
  dsimp only
  obtain ⟨tail,split⟩ := inspectedPrefix (some x::xs) 0 0
  refine ⟨tail,split,?_⟩
  have skip := consumeReserved g (reserve g b (inspected 0 0 (some x::xs)))
    _ tail ok (by rw [preserve]; exact room g b _ ok worth)
  rw [split,preserve] at skip
  rw [startScan g b x xs full active worth]
  simp only [skip]

#print axioms exactSpace
#print axioms room
#print axioms consumeReserved
#print axioms startScan
#print axioms oncePerRun

end Ghost.HistoryRecords
