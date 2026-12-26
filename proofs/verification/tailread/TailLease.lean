import TailRead

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

theorem balancedLoop (source : LeafSource) (n : Nat) (active : Bool) (ss : List Slot) :
    balanced active (readLoop source n active ss).actions := by
  induction ss generalizing active with
  | nil => exact balancedFinish _
  | cons s ss ih =>
    rw [readLoop]
    dsimp only
    split
    · exact balancedFetch _ _ _ _ (balancedFinish _)
    · exact balancedFetch _ _ _ _ (ih _)

theorem orderedRelease (source : LeafSource) (n : Nat) (disk : Bool) (failed : Option Nat)
    (ss : List Slot) : balanced (useScan ss.length disk && failed.isNone)
      (readRun source n disk failed ss).actions := by
  cases failed <;> by_cases h : useScan ss.length disk = true <;>
    simp [readRun,h,balancedLoop,balanced]

theorem onePhysicalRelease (source : LeafSource) (n : Nat) (disk : Bool) (failed : Option Nat)
    (ss : List Slot) :
    (readRun source n disk failed ss).actions.count .release =
      if useScan ss.length disk && failed.isNone then 1 else 0 :=
  oneRelease _ _ (orderedRelease source n disk failed ss)

-- One advance per valid, consecutive stored value. There are no
-- point reads on a successful scan with no gaps.
theorem denseActions (source : LeafSource) (n : Nat) (ss : List Slot)
    (clean : ∀ s ∈ ss, ∃ raw e, nextWord source s.position = .found raw ∧
      checkedEntry n s (.found raw) = .ok e) :
    (readLoop source n true ss).actions =
      ss.map (fun s => .advance s.position) ++ [.release] := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨raw,e,hit,ok⟩ := clean s (by simp)
    have tail := ih (fun r mem => clean r (by simp [mem]))
    rw [readLoop]
    simp [fetch,hit,ok,tail]

theorem loopBound (source : LeafSource) (n : Nat) (active : Bool) (ss : List Slot) :
    (readLoop source n active ss).actions.length ≤ ss.length + if active then 2 else 0 := by
  induction ss generalizing active with
  | nil => cases active <;> simp [readLoop,finishRead]
  | cons s ss ih =>
    have point := ih false
    have scan := ih true
    simp only [Bool.false_eq_true, if_false, Nat.add_zero, if_true] at point scan
    rw [readLoop]
    dsimp only
    split <;> cases active <;> cases h : nextWord source s.position <;>
      simp [fetch,h,finishRead] <;> omega

theorem boundedRun (source : LeafSource) (n : Nat) (disk : Bool) (failed : Option Nat)
    (s : Slot) (ss : List Slot) :
    (readRun source n disk failed ((s::ss).take (runSize s ss))).actions.length ≤ 4098 := by
  rw [runPrefix]
  have room := (runBound s ss).2.2
  unfold pageWidth at room
  have bound := fun active => loopBound source n active (series s 0 (runSize s ss))
  have p := bound false
  have d := bound true
  simp only [seriesLength,Bool.false_eq_true,if_false,Nat.add_zero,if_true] at p d
  unfold readRun
  split
  · cases failed
    · exact Nat.le_trans d (by omega)
    · simp
  · exact Nat.le_trans p (by omega)

theorem firstFailure (source : LeafSource) (n : Nat) (active : Bool)
    (before after : List Slot) (s : Slot) (err : Problem)
    (consistent : Consistent source ((before ++ s::after).map Slot.position))
    (ok : ∀ r ∈ before, ∃ e, checkedEntry n r (source.point r.position) = .ok e)
    (bad : checkedEntry n s (source.point s.position) = .error err) :
    (readLoop source n active (before ++ s::after)).result = .error err := by
  rw [sameLoop _ _ _ _ consistent]
  clear consistent
  induction before with
  | nil => simp [originalRead,bad]
  | cons hd tl ih =>
    obtain ⟨e,eq⟩ := ok hd (by simp)
    have tail := ih (fun r mem => ok r (by simp [mem]))
    simp [originalRead,eq,tail,addEntry]

-- point reads, iterator advances and physical releases are counted here.
-- A failed acquisition has no corresponding release. A failed read never
-- retries an I/O error and keeps no successful prefix in its result.
#print axioms balancedLoop
#print axioms orderedRelease
#print axioms onePhysicalRelease
#print axioms denseActions
#print axioms loopBound
#print axioms boundedRun
#print axioms firstFailure

end Ghost.TailRead
