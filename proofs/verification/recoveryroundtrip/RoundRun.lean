import RoundCopy

namespace Ghost.RecoveryRoundtrip

open StateCopy

-- A nonempty ordinary block. Each phase is followed by an intermediate
-- root, and the caller may switch to a copied state at any boundary.
inductive Run (b : Base) : Point → StateFinal.Writes → Prop
  | first (x : Batch) : Run b (phase b (start b) x) x.writes
  | next {p xs} (run : Run b p xs) (x : Batch) :
    Run b (phase b p x) (xs ++ x.writes)
  | copy {p xs} (run : Run b p xs) : Run b (duplicate b p) xs

structure Result (b : Base) (p : Point) (xs : StateFinal.Writes) : Prop where
  ready : Ready b p
  owner : (newest (.account b.owner) p.edits).isSome = true
  value : StateFinal.book p.obj.cells = StateFinal.patch b.disk xs
  size : (labels b p).length ≤ xs.length
  subset : ∀ k ∈ labels b p, k ∈ xs.map Prod.fst

variable {b : Base} {p : Point} {xs : StateFinal.Writes}

theorem labelsEmit (b : Base) (v : Nat → Stored) (ks : List Nat) :
    (emitted b v ks).filterMap (label b.owner) = ks.reverse := by
  unfold emitted
  generalize ks.reverse = keys
  induction keys with
  | nil => rfl
  | cons k keys ih => simp [label,ih]

theorem phaseLabels (b : Base) (p : Point) (x : Batch) :
    labels b (phase b p x) = (changed p x).reverse ++ labels b p := by
  simp [labels,phase,label,List.filterMap_append,labelsEmit]

theorem accountWritten (b : Base) (p : Point) (x : Batch) :
    (newest (.account b.owner) (phase b p x).edits).isSome = true := by
  simp [phase,newest]

theorem changedSubset (p : Point) (x : Batch) (k : Nat) (mem : k ∈ changed p x) :
    k ∈ x.writes.map Prod.fst := (uniqueKeys _ _).mp (List.mem_filter.mp mem).1

theorem changedCount (p : Point) (x : Batch) : (changed p x).length ≤ x.writes.length := by
  unfold changed
  refine Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (uniqueSize _) ?_)
  simp

theorem advance (words : Words b) (r : Ready b p)
    (value : StateFinal.book p.obj.cells = StateFinal.patch b.disk xs)
    (size : (labels b p).length ≤ xs.length)
    (subset : ∀ k ∈ labels b p, k ∈ xs.map Prod.fst) (x : Batch) :
    Result b (phase b p x) (xs ++ x.writes) := by
  refine ⟨phaseReady words r x,accountWritten _ _ _,?_,?_,?_⟩
  · have next : StateFinal.book (phase b p x).obj.cells = target p x :=
      congrArg StateFinal.View.values (rooted r x).2.2
    rw [next,target,value,StateFinal.patch,StateFinal.patch,StateFinal.patch,List.foldl_append]
  · rw [phaseLabels,List.length_append,List.length_reverse,List.length_append]
    have bound := changedCount p x
    omega
  · intro k hit
    rw [phaseLabels,List.mem_append,List.mem_reverse] at hit
    rw [List.map_append,List.mem_append]
    exact hit.elim (fun h => .inr (changedSubset p x k h)) (fun h => .inl (subset k h))

theorem reached (words : Words b) (run : Run b p xs) : Result b p xs := by
  induction run with
  | first x =>
    exact advance (xs := []) words (startReady b) rfl (Nat.le_refl 0) (by simp [labels,start]) x
  | next _ x ih => exact advance words ih.ready ih.value ih.size ih.subset x
  | copy _ ih => exact ⟨copyReady ih.ready,ih.owner,ih.value,ih.size,ih.subset⟩

theorem readCommitted (words : Words b) (run : Run b p xs) (source : StateFinal.Backend)
    (k : Nat) :
    StateFinal.get source (StateFinal.nodeCommit p.obj) k = StateFinal.patch b.disk xs k ∧
    StateFinal.getCommitted source (StateFinal.nodeCommit p.obj) k =
      StateFinal.patch b.disk xs k := by
  have h := reached words run
  rw [← h.value]
  exact StateFinal.commitRead source h.ready.well k

theorem stagedBytes (words : Words b) (run : Run b p xs) (k : Nat) :
    current id b.values p.fields (.slot b.owner k) = stored b (StateFinal.patch b.disk xs k) := by
  have h := reached words run
  rw [h.ready.slots,h.value]

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.labelsEmit
#print axioms Ghost.RecoveryRoundtrip.phaseLabels
#print axioms Ghost.RecoveryRoundtrip.accountWritten
#print axioms Ghost.RecoveryRoundtrip.changedSubset
#print axioms Ghost.RecoveryRoundtrip.changedCount
#print axioms Ghost.RecoveryRoundtrip.advance
#print axioms Ghost.RecoveryRoundtrip.reached
#print axioms Ghost.RecoveryRoundtrip.readCommitted
#print axioms Ghost.RecoveryRoundtrip.stagedBytes
