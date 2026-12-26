import PageNotes

namespace Ghost.SnapshotPages

-- Original per-record upper loop, with no page-level suffix buffer.
def priorRecord (p off : Nat) (lower upper : Siblings) (withLeaf : Bool) (leaf : Bytes) :=
  let initial := if withLeaf then leaf else []
  let block := pathBytes pageLevels off lower initial
  pathBytes (depth - pageLevels) p upper block

def priorPage (p : Nat) (lower upper : Siblings) (withLeaf : Bool) (leaves : List Bytes) :=
  leaves.zipIdx.map fun (leaf, off) => priorRecord p off lower upper withLeaf leaf

theorem concatPath (levels pos : Nat) (read : Siblings) (initial : Bytes) :
    pathBytes levels pos read initial = initial ++ pathBytes levels pos read [] := by
  induction levels with
  | zero => simp [pathBytes]
  | succ k ih =>
    unfold pathBytes at *
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih]
    simp [List.append_assoc]

theorem sameRecord (p off : Nat) (lower upper : Siblings) (withLeaf : Bool) (leaf : Bytes) :
    priorRecord p off lower upper withLeaf leaf =
      pathBytes pageLevels off lower (if withLeaf then leaf else []) ++
      pathBytes (depth - pageLevels) p upper [] :=
  concatPath _ _ _ _

theorem sameWitnesses (p : Nat) (lower upper : Siblings) (withLeaf : Bool)
    (leaves : List Bytes) :
    sharedPage p lower upper withLeaf leaves = priorPage p lower upper withLeaf leaves := by
  unfold sharedPage priorPage
  apply List.map_congr_left
  rintro ⟨leaf, off⟩ _
  exact (sameRecord p off lower upper withLeaf leaf).symm

theorem witnessCount (p : Nat) (lower upper : Siblings) (withLeaf : Bool)
    (leaves : List Bytes) :
    (sharedPage p lower upper withLeaf leaves).length = leaves.length := by
  simp [sharedPage]

def fixed (read : Siblings) : Prop := ∀ k pos, (read k pos).length = hashBytes

theorem pathWidth (levels pos : Nat) (read : Siblings) (initial : Bytes) (ok : fixed read) :
    (pathBytes levels pos read initial).length = initial.length + levels * hashBytes := by
  induction levels with
  | zero => simp [pathBytes]
  | succ k ih =>
    unfold pathBytes at *
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, ih, ok k _, Nat.succ_mul, Nat.add_assoc]

theorem sharedTailWidth (p : Nat) (upper : Siblings) (ok : fixed upper) :
    (pathBytes (depth - pageLevels) p upper []).length = 640 := by
  rw [pathWidth _ _ _ _ ok]
  rfl

theorem recordWidth (p off : Nat) (lower upper : Siblings) (withLeaf : Bool)
    (leaf : Bytes) (lo : fixed lower) (hi : fixed upper) (full : leaf.length = hashBytes) :
    (priorRecord p off lower upper withLeaf leaf).length = witnessSize withLeaf := by
  rw [priorRecord, pathWidth _ _ _ _ hi, pathWidth _ _ _ _ lo]
  cases withLeaf <;> simp [full, witnessSize, depth, pageLevels, hashBytes]

theorem sharedWidth (p : Nat) (lower upper : Siblings) (withLeaf : Bool) (leaves : List Bytes)
    (lo : fixed lower) (hi : fixed upper) (full : ∀ x ∈ leaves, x.length = hashBytes) :
    ∀ record ∈ sharedPage p lower upper withLeaf leaves, record.length = witnessSize withLeaf := by
  rw [sameWitnesses]
  intro record hit
  obtain ⟨⟨x, off⟩, index, rfl⟩ := List.mem_map.mp hit
  have member : x ∈ leaves := by
    rw [← List.zipIdx_map_fst 0 leaves]
    exact List.mem_map_of_mem index
  exact recordWidth _ _ _ _ _ _ lo hi (full x member)

theorem pageAllocation (count : Nat) (small : count ≤ pageLeaves) (withLeaf : Bool) :
    count * witnessSize withLeaf ≤ 4325376 := by
  cases withLeaf <;> simp [witnessSize, depth, hashBytes, pageLeaves] at * <;> omega

theorem sameSuffix (p off : Nat) (lower upper : Siblings) (withLeaf : Bool) (leaf : Bytes)
    (lo : fixed lower) (full : leaf.length = hashBytes) :
    (priorRecord p off lower upper withLeaf leaf).drop
      (pageLevels * hashBytes + if withLeaf then hashBytes else 0) =
        pathBytes (depth - pageLevels) p upper [] := by
  rw [sameRecord]
  apply List.drop_left'
  rw [pathWidth _ _ _ _ lo]
  cases withLeaf <;> simp [full, Nat.add_comm]

#print axioms concatPath
#print axioms sameRecord
#print axioms sameWitnesses
#print axioms witnessCount
#print axioms pathWidth
#print axioms sharedTailWidth
#print axioms recordWidth
#print axioms sharedWidth
#print axioms pageAllocation
#print axioms sameSuffix

end Ghost.SnapshotPages
