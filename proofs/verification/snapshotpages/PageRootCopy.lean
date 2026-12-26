import PageRootBatch

namespace Ghost.SnapshotPages

-- This is the same exact-key check as the leaf reader. Only a 32-byte
-- value is copied. An invalid width triggers the existing point decoder.
def rootProbe (s : LeafSource) (p : Nat) : LeafWord :=
  match nextWord s p with
  | .found b => if b.length = hashBytes then .found b else .absent
  | other => other

theorem rootHit (s : LeafSource) (p : Nat) (b : Bytes) :
    rootProbe s p = .found b ↔ nextWord s p = .found b ∧ b.length = hashBytes := by
  cases h : nextWord s p with
  | found v =>
    by_cases valid : v.length = hashBytes
    · simp [rootProbe,h,valid]
      exact fun eq => eq ▸ valid
    · simp [rootProbe,h,valid]
      intro eq
      exact eq ▸ valid
  | _ => simp [rootProbe,h]

structure RootBatch where
  values : List Bytes
  pending : List Nat
  failure : Option Nat
  actions : List LeafAction
  deriving DecidableEq

def copiedRoot (p : Nat) (b : Bytes) (rest : RootBatch) : RootBatch :=
  {rest with values := b :: rest.values, actions := .advance p :: rest.actions}

def copyRoots (s : LeafSource) : List Nat → RootBatch
  | [] => ⟨[],[],none,[.release]⟩
  | p::ps =>
    match rootProbe s p with
    | .found b => copiedRoot p b (copyRoots s ps)
    | .absent => ⟨[],p::ps,none,[.advance p,.release]⟩
    | .failed e => ⟨[],p::ps,some e,[.advance p,.release]⟩

theorem rootRetry (s : LeafSource) (p : Nat) (ps : List Nat)
    (gap : nextWord s p = .absent ∨ ∃ b, nextWord s p = .found b ∧ b.length ≠ hashBytes) :
    copyRoots s (p::ps) = ⟨[],p::ps,none,[.advance p,.release]⟩ := by
  rcases gap with h | ⟨b,h,size⟩
  · simp [copyRoots,rootProbe,h]
  · simp [copyRoots,rootProbe,h,size]

theorem rootIO (s : LeafSource) (p e : Nat) (ps : List Nat)
    (failed : nextWord s p = .failed e) :
    copyRoots s (p::ps) = ⟨[],p::ps,some e,[.advance p,.release]⟩ := by
  simp [copyRoots,rootProbe,failed]

theorem rootLease (s : LeafSource) (ps : List Nat) :
    balanced true (copyRoots s ps).actions ∧
    (copyRoots s ps).actions.length ≤ ps.length + 1 := by
  induction ps with
  | nil => simp [copyRoots,balanced]
  | cons p ps ih =>
    cases h : rootProbe s p <;> simp [copyRoots,h,copiedRoot,balanced] <;> exact ih

theorem rootLeaseBound (s : LeafSource) (count : Nat) (ps : List Nat) (hit : ps ∈ rootWindows count) :
    (copyRoots s ps).actions.count .release = 1 ∧ (copyRoots s ps).actions.length ≤ 4097 := by
  obtain ⟨safe,cost⟩ := rootLease s ps
  have limit := (rootBatchSize _ _ _ ps hit).2
  exact ⟨oneRelease _ _ safe,by omega⟩

theorem rootSuffix (s : LeafSource) (ps : List Nat) :
    (copyRoots s ps).values.length ≤ ps.length ∧
    (copyRoots s ps).pending = ps.drop (copyRoots s ps).values.length := by
  induction ps with
  | nil => simp [copyRoots]
  | cons p ps ih =>
    cases h : rootProbe s p <;> simp [copyRoots,h,copiedRoot] <;> exact ih

-- A first gap or error retains the exact copied prefix. All earlier reads
-- advanced once each, and no later key is needed to produce this result.
theorem rootAfterPrefix (s : LeafSource) (pre tail : List Nat) (row : Nat → Bytes)
    (ok : ∀ p ∈ pre, rootProbe s p = .found (row p)) :
    copyRoots s (pre ++ tail) =
      {copyRoots s tail with
        values := pre.map row ++ (copyRoots s tail).values
        actions := pre.map LeafAction.advance ++ (copyRoots s tail).actions} := by
  induction pre with
  | nil => simp
  | cons p ps ih =>
    simp [copyRoots,ok p (by simp),ih (fun j hj => ok j (by simp [hj])),copiedRoot]

theorem completeRootBatch (s : LeafSource) (ps : List Nat) (row : Nat → Bytes)
    (ok : ∀ p ∈ ps, rootProbe s p = .found (row p)) :
    copyRoots s ps = ⟨ps.map row,[],none,ps.map LeafAction.advance ++ [.release]⟩ := by
  simpa [copyRoots] using rootAfterPrefix s ps [] row ok

theorem rootWindowCount (fuel first size : Nat) (enough : size-first ≤ fuel) :
    (rootPlan fuel first size).length = (size - first + 4095) / 4096 := by
  induction fuel generalizing first with
  | zero => rw [rootPlan,List.length_nil]; omega
  | succ fuel ih =>
    by_cases more : first < size
    · have step := rootStep first size more
      simp only [rootPlan,more,if_true,List.length_cons,
        ih _ (by omega : size-rootEnd first size ≤ fuel)]
      unfold rootEnd rootLimit
      omega
    · simp only [rootPlan,more,if_false,List.length_nil]
      omega

-- For a complete table each key is advanced exactly once and each
-- nonempty batch incurs one release. Acquisition itself is not an action.
theorem denseRootCost (s : LeafSource) (count : Nat) (row : Nat → Bytes)
    (complete : ∀ p < fullRoots count, rootProbe s p = .found (row p)) :
    ((rootWindows count).map (fun ps => (copyRoots s ps).actions.length)).sum =
      fullRoots count + (fullRoots count + 4095) / 4096 := by
  have steps : ∀ batches : List (List Nat), (∀ p ∈ batches.flatten, p < fullRoots count) →
      (batches.map (fun ps => (copyRoots s ps).actions.length)).sum =
        batches.flatten.length + batches.length := by
    intro batches
    induction batches with
    | nil => simp
    | cons ps rest ih =>
      intro live
      have batch := completeRootBatch s ps row (fun p hp => complete p (live p (by simp [hp])))
      have tail := ih (fun p hp => live p (by simp [hp]))
      rw [List.map_cons,List.sum_cons,batch,tail]
      simp
      omega
  rw [steps _ (by simp [rootPrefix]),rootPrefix,List.length_range]
  simp [rootWindows,rootWindowCount _ _ _ (Nat.sub_le _ _)]

#print axioms rootWindowCount
#print axioms denseRootCost
#print axioms rootHit
#print axioms rootRetry
#print axioms rootIO
#print axioms rootLease
#print axioms rootLeaseBound
#print axioms rootSuffix
#print axioms rootAfterPrefix
#print axioms completeRootBatch

end Ghost.SnapshotPages
