import Ordinary

namespace Ghost.RecoveryRoundtrip

open StateCopy

variable {b : Base} {p : Point} {fs : Fields} {edits : Edits}

theorem separate : Separate id := fun _ _ eq => eq

theorem emitTrace (b : Base) (trace : History id b.values fs edits)
    (v : Nat → Stored) (ks : List Nat) :
    History id b.values (ks.foldl (emit b v) fs) (emitted b v ks ++ edits) := by
  induction ks generalizing fs edits with
  | nil => exact trace
  | cons k ks ih =>
    simpa only [emitted,List.foldl_cons,List.reverse_cons,List.map_append,List.map_cons,
      List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using
      ih (.set trace (.slot b.owner k) (v k))

theorem emitSupport (b : Base) (support : Only b.owner fs)
    (v : Nat → Stored) (ks : List Nat) :
    Only b.owner (ks.foldl (emit b v) fs) := by
  induction ks generalizing fs with
  | nil => exact support
  | cons k ks ih =>
    apply ih
    refine ⟨support.accounts,?_,support.accountsOrigin,?_⟩
    · intro a ne
      simp [emit,update,putNested,write,ne,support.storages a ne]
    · intro a ne
      simp [emit,update,putNested,write,ne,support.storagesOrigin a ne]

theorem emitSlot (b : Base) (fs : Fields) (v : Nat → Stored) (ks : List Nat) (k : Nat) :
    current id b.values (ks.foldl (emit b v) fs) (.slot b.owner k) =
    if k ∈ ks then v k else current id b.values fs (.slot b.owner k) := by
  induction ks generalizing fs with
  | nil => simp
  | cons i ks ih =>
    rw [List.foldl_cons,ih]
    by_cases eq : k = i
    · subst i
      simp [emit,currentHere]
    · have ne : Key.slot b.owner k ≠ .slot b.owner i := by simp [eq]
      have unchanged : current id b.values (emit b v fs i) (.slot b.owner k) =
          current id b.values fs (.slot b.owner k) := by
        rw [emit,current,differentStaged _ _ _ _ _ _ ne separate]
        rfl
      simp [unchanged,eq]

theorem phaseTrace (r : Ready b p) (x : Batch) :
    History id b.values (phase b p x).fields (phase b p x).edits :=
  .set (emitTrace b r.trace (output b p x) (changed p x)) (.account b.owner) (some x.slim)

theorem phaseSupport (r : Ready b p) (x : Batch) : Only b.owner (phase b p x).fields := by
  have h := emitSupport b r.only (output b p x) (changed p x)
  refine ⟨?_,h.storages,?_,h.storagesOrigin⟩
  · intro a ne
    simp [phase,update,write,ne,h.accounts a ne]
  · intro a ne
    simp [phase,update,write,ne,h.accountsOrigin a ne]

theorem phaseCurrent (words : Words b) (r : Ready b p) (x : Batch) (k : Nat) :
    current id b.values (phase b p x).fields (.slot b.owner k) =
      stored b (target p x k) := by
  change current id b.values
    (update id b.values ((changed p x).foldl (emit b (output b p x)) p.fields)
      (.account b.owner) (some x.slim)) (.slot b.owner k) = _
  have ne : Key.slot b.owner k ≠ .account b.owner := by simp
  unfold current
  rw [differentStaged _ _ _ _ _ _ ne separate]
  change current id b.values ((changed p x).foldl (emit b (output b p x)) p.fields)
    (.slot b.owner k) = _
  rw [emitSlot,r.slots,outputExact words r]
  split
  · rfl
  next miss =>
    have eq := Decidable.byContradiction (fun ne => miss ((changedExact r x k).mpr ne))
    rw [eq]

theorem phaseReady (words : Words b) (r : Ready b p) (x : Batch) : Ready b (phase b p x) := by
  obtain ⟨well,quiet,image⟩ := rooted r x
  refine ⟨well,congrArg StateFinal.View.live image,quiet,phaseTrace r x,phaseSupport r x,
    currentHere id b.values ((changed p x).foldl (emit b (output b p x)) p.fields)
      (.account b.owner) (some x.slim),fun k => ?_⟩
  have value : StateFinal.book (phase b p x).obj.cells k = target p x k :=
    congrArg (fun a => a.values k) image
  rw [value,phaseCurrent words r]

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.separate
#print axioms Ghost.RecoveryRoundtrip.emitTrace
#print axioms Ghost.RecoveryRoundtrip.emitSupport
#print axioms Ghost.RecoveryRoundtrip.emitSlot
#print axioms Ghost.RecoveryRoundtrip.phaseTrace
#print axioms Ghost.RecoveryRoundtrip.phaseSupport
#print axioms Ghost.RecoveryRoundtrip.phaseCurrent
#print axioms Ghost.RecoveryRoundtrip.phaseReady
