import StorageLayout

namespace Ghost.Storage

theorem parentPredecessor (n : Nat) (positive : 0 < n) (word : n < 2^64) :
    parentHeight n = n - 1 := by
  unfold parentHeight
  omega

theorem parentWrap : parentHeight 0 = 2^64 - 1 := by decide

-- Even the header and TD keys, which start with the same byte, have
-- distinguishable wire shapes.
theorem separateKinds (a b : Kind) : keyShape a = keyShape b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem exactBatch (b : Block) (ptd : Nat) : blockBatch b ptd =
    [⟨⟨.td, some b.height, b.hash⟩, b.difficulty + ptd⟩,
     ⟨⟨.body, some b.height, b.hash⟩, b.body⟩,
     ⟨⟨.number, none, b.hash⟩, b.height⟩,
     ⟨⟨.header, some b.height, b.hash⟩, b.header⟩,
     ⟨⟨.receipts, some b.height, b.hash⟩, b.receipts⟩] ++ b.preimages.map imageEntry := rfl

theorem batchSize (b : Block) (ptd : Nat) :
    (blockBatch b ptd).length = 5 + b.preimages.length := by
  simp [exactBatch]
  omega

theorem totalIncreases (b : Block) (ptd : Nat) (positive : 0 < b.difficulty) :
    ptd < (((blockBatch b ptd)[0]?).map Entry.value).getD 0 := by
  change ptd < b.difficulty + ptd
  omega

theorem imageKeys (ps : List (Nat × Nat)) (h : (ps.map Prod.fst).Nodup) :
    ((ps.map imageEntry).map Entry.key).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    simp [imageEntry] at h ⊢
    exact h.1

theorem distinctBatchKeys (b : Block) (ptd : Nat) (unique : (b.preimages.map Prod.fst).Nodup) :
    ((blockBatch b ptd).map Entry.key).Nodup := by
  have h := imageKeys b.preimages unique
  simp [exactBatch, imageEntry] at h ⊢
  exact h

-- Go may enumerate the preimage map in any order. Permuting that part
-- preserves the entire multiset of writes and the fixed leading five.
theorem preimagePermutation (b : Block) (ptd : Nat) (ps : List (Nat × Nat))
    (perm : b.preimages.Perm ps) :
    (blockBatch b ptd).Perm (blockBatch {b with preimages := ps} ptd) := by
  rw [exactBatch, exactBatch]
  exact (perm.map imageEntry).append_left _

#print axioms parentPredecessor
#print axioms parentWrap
#print axioms separateKinds
#print axioms exactBatch
#print axioms batchSize
#print axioms totalIncreases
#print axioms imageKeys
#print axioms distinctBatchKeys
#print axioms preimagePermutation

end Ghost.Storage
