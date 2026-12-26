import StateHistory

namespace Ghost.StateFinal

structure BaseAt (a : Account) (disk : Key → Word) : Prop where
  same : ∀ k, (a.cells k).base = disk k
  absent : a.live = false → a.cleared = false → disk = zeroes

variable {a : Account} {t : Table} {disk : Key → Word}

theorem freshBase (live : Bool) (f : Key → Word) :
    BaseAt (fresh live f) (if live then f else zeroes) := by
  cases live <;> exact ⟨fun _ => rfl,by simp [fresh]⟩

theorem resetBase (h : BaseAt a disk) : BaseAt (reset a) disk := by
  unfold reset
  split
  · exact ⟨h.same,by simp⟩
  next missing =>
    simp at missing
    rw [h.absent missing.1 missing.2]
    exact freshBase true zeroes

theorem keepBase (h : BaseAt a disk) (r : Reach a.cells t) : BaseAt {a with cells := t} disk :=
  ⟨fun k => (r k).base.trans (h.same k),h.absent⟩

theorem finishBase (h : BaseAt a disk) (tx : Tx) (dirty : Bool) (r : Reach a.cells t) :
    BaseAt (nodeFinish a tx dirty t) disk := by
  unfold nodeFinish
  split
  · split
    · exact ⟨h.same,by simp [remove]⟩
    · refine ⟨fun k => ?_,h.absent⟩
      exact (finalValue (t k)).2.2.2.2.2.1.trans ((r k).base.trans (h.same k))
  · exact keepBase h r

theorem txBase (source : Backend) (h : BaseAt a disk) (w : Well a) (tx : Tx) :
    BaseAt (nodeTx source a tx) disk := by
  have b : BaseAt (opened a tx) disk := by
    unfold opened
    split
    · exact resetBase h
    · exact h
  have g := (preparation w tx).1.good
  unfold nodeTx
  simp only
  split
  · split
    · exact h
    · exact keepBase b (revertBatch source g tx.writes).reach
  · exact finishBase b tx _ (batch source g tx.writes).reach

theorem rootBase (h : BaseAt a disk) (w : Well a) : BaseAt (nodeRoot a) disk := by
  unfold nodeRoot
  split
  · split
    · exact ⟨fun k => (flush (w.good k)).base.trans (h.same k),h.absent⟩
    · exact ⟨h.same,h.absent⟩
  · exact h

theorem blockBase (source : Backend) (h : BaseAt a disk) (w : Well a)
    (xs : List Step) (within : Step.commit ∉ xs) :
    BaseAt (xs.foldl (nodeStep source) a) disk := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    apply ih _ (step source w x).1 (fun mem => within (List.mem_cons_of_mem _ mem))
    cases x with
    | tx tx => exact txBase source h w tx
    | root => exact rootBase h w
    | commit => exact False.elim (within List.mem_cons_self)

theorem hashOrigin (c aborted : Bool) (s : Slot) :
    nodeOrigin false c aborted s = (false,s.first) := rfl

theorem limitedOrigin (s : Slot) : nodeOrigin true true true s = (true,none) := rfl

theorem pathOrigin {c : Bool} {s : Slot} (g : Good c s) :
    let origin := (nodeOrigin true c false s).2
    (∀ v, origin = some v → v = s.base) ∧ (origin = none → s.trie = s.base) := by
  cases c <;> rcases g.tracked with ⟨first,_,same⟩|⟨first,_⟩ <;>
    by_cases z : s.base = 0 <;> simp_all [nodeOrigin,start] <;> grind

-- With a complete enumeration of the old storage, each path-backend
-- origin is a block-start value, and a changed slot cannot be missing.
theorem blockOrigin (source : Backend) (h : BaseAt a disk) (w : Well a)
    (xs : List Step) (within : Step.commit ∉ xs) (k : Key) :
    let final := nodeRoot (xs.foldl (nodeStep source) a)
    let origin := (nodeOrigin true final.cleared false (final.cells k)).2
    (∀ v, origin = some v → v = disk k) ∧
      ((xs.foldl expectedStep (view a)).values k ≠ disk k → origin = some (disk k)) := by
  obtain ⟨well,visible⟩ := history source w xs
  have r := root well
  have base := (rootBase (blockBase source h w xs within) well).same k
  obtain ⟨first,missing⟩ := pathOrigin (r.well.good k)
  rw [base] at first missing
  refine ⟨first,fun changed => ?_⟩
  cases e : (nodeOrigin true (nodeRoot (xs.foldl (nodeStep source) a)).cleared false
      ((nodeRoot (xs.foldl (nodeStep source) a)).cells k)).2 with
  | some v => exact congrArg some (first v e)
  | none =>
    exfalso
    apply changed
    rw [← visible,← r.image k]
    exact missing e

end Ghost.StateFinal

#print axioms Ghost.StateFinal.freshBase
#print axioms Ghost.StateFinal.resetBase
#print axioms Ghost.StateFinal.keepBase
#print axioms Ghost.StateFinal.finishBase
#print axioms Ghost.StateFinal.txBase
#print axioms Ghost.StateFinal.rootBase
#print axioms Ghost.StateFinal.blockBase
#print axioms Ghost.StateFinal.hashOrigin
#print axioms Ghost.StateFinal.limitedOrigin
#print axioms Ghost.StateFinal.pathOrigin
#print axioms Ghost.StateFinal.blockOrigin
