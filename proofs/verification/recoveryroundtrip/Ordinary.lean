import RoundValues

namespace Ghost.RecoveryRoundtrip

open StateFinal

variable {b : Base} {p : Point}

theorem uniqueKeys (ks : List Nat) (i : Nat) : i ∈ unique ks ↔ i ∈ ks := by
  induction ks with
  | nil => simp [unique]
  | cons k ks ih =>
    by_cases h : k ∈ ks
    · simp only [unique,if_pos h,ih,List.mem_cons]
      exact ⟨.inr,fun mem => mem.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [unique,h,ih]

theorem uniqueSize (ks : List Nat) : (unique ks).length ≤ ks.length := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    unfold unique
    split <;> simp only [List.length_cons] <;> omega

theorem uniqueOnce (ks : List Nat) : (unique ks).Nodup := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    simp only [unique]
    split
    · exact ih
    next miss => exact List.nodup_cons.mpr ⟨fun hit => miss ((uniqueKeys _ _).mp hit),ih⟩

theorem startReady (b : Base) : Ready b (start b) := by
  refine ⟨freshWell _ _,rfl,rfl,.start,?_,rfl,fun _ => rfl⟩
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem pendingView (r : Ready b p) (x : Batch) :
    Well (pending p x) ∧ view (pending p x) = ⟨true,target p x⟩ := by
  obtain ⟨ok,v⟩ := transaction x.source r.well x.tx
  exact ⟨ok,v.trans (by simp [expected,Batch.tx,view,target,r.live])⟩

theorem pendingTrie (r : Ready b p) (x : Batch) (k : Nat) :
    ((pending p x).cells k).trie = book p.obj.cells k := by
  have same := ((batch x.source r.well.good x.writes).reach k).trie
  have old := (r.well.settled k).trans (r.well.quiet r.quiet k)
  simp [pending,nodeTx,opened,openNeeded,Batch.tx,r.live,nodeFinish]
  exact (finalValue _).2.2.2.2.1.trans (same.trans old.symm)

theorem emittedAction (r : Ready b p) (x : Batch) (k : Nat) :
    action p x k = effect (book p.obj.cells k) (target p x k) := by
  obtain ⟨ok,v⟩ := pendingView r x
  have next : latest ((pending p x).cells k) = target p x k :=
    congrArg (fun a => a.values k) v
  rw [action,(flush (ok.good k)).action,pendingTrie r,next]

theorem changedExact (r : Ready b p) (x : Batch) (k : Nat) :
    k ∈ changed p x ↔ target p x k ≠ book p.obj.cells k := by
  have has : target p x k ≠ book p.obj.cells k → k ∈ x.writes.map Prod.fst := by
    intro changed
    apply Classical.byContradiction
    intro miss
    apply changed
    exact unrelated _ _ _ (fun pair mem eq => miss (List.mem_map.mpr ⟨pair,mem,eq⟩))
  simp only [changed,List.mem_filter,uniqueKeys,decide_eq_true_eq,emittedAction r,effect]
  split
  next same => simp [same]
  next ne =>
    have hit := has ne
    split <;> simp [hit,ne]

theorem outputExact (words : Words b) (r : Ready b p) (x : Batch) (k : Nat) :
    output b p x k = stored b (target p x k) := by
  rw [output,pendingTrie r,emittedAction r,actionEncoding b.word words.zero]
  rfl

theorem rooted (r : Ready b p) (x : Batch) :
    Well (phase b p x).obj ∧ (phase b p x).obj.waiting = false ∧
    view (phase b p x).obj = ⟨true,target p x⟩ := by
  obtain ⟨ok,v⟩ := pendingView r x
  have done := root ok
  exact ⟨done.well,done.done,done.same.trans v⟩

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.uniqueKeys
#print axioms Ghost.RecoveryRoundtrip.uniqueSize
#print axioms Ghost.RecoveryRoundtrip.uniqueOnce
#print axioms Ghost.RecoveryRoundtrip.startReady
#print axioms Ghost.RecoveryRoundtrip.pendingView
#print axioms Ghost.RecoveryRoundtrip.pendingTrie
#print axioms Ghost.RecoveryRoundtrip.emittedAction
#print axioms Ghost.RecoveryRoundtrip.changedExact
#print axioms Ghost.RecoveryRoundtrip.outputExact
#print axioms Ghost.RecoveryRoundtrip.rooted
