import BlockStorage

namespace Ghost.Storage

-- Abstract values for the six raw block-data key families. A successful
-- batch applies its puts in order. This excludes state-trie storage.
abbrev Store := Key → Option Nat

def put (s : Store) (e : Entry) : Store := fun k =>
  if k = e.key then some e.value else s k

def install (s : Store) (entries : List Entry) : Store := entries.foldl put s

theorem otherKeys (s : Store) (entries : List Entry) (k : Key)
    (other : k ∉ entries.map Entry.key) : install s entries k = s k := by
  induction entries generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at other
    change install (put s e) es k = _
    rw [ih _ other.2]
    simp [put, other.1]

theorem installed (s : Store) (entries : List Entry) (e : Entry)
    (unique : (entries.map Entry.key).Nodup) (present : e ∈ entries) :
    install s entries e.key = some e.value := by
  induction entries generalizing s with
  | nil => simp at present
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    change install (put s a) as e.key = _
    rcases List.mem_cons.mp present with rfl | tail
    · rw [otherKeys _ _ _ unique.1]
      simp [put]
    · exact ih _ unique.2 tail

-- An explicit backend assumption, scoped to the keys in these batches.
-- Other writes can occur so long as they preserve those values.
def visible (prior after : Store) (r : Outcome) : Prop :=
  .batch ∈ acknowledgments r →
    ∀ k ∈ (batches r).flatten.map Entry.key, after k = ((batches r).foldl install prior) k

-- No assumption about the later state or archive return is needed.
theorem retainedValue (x : Input) (ptd : Nat) (parent : x.parentTD = some ptd)
    (written : x.batchFailed = false) (unique : (x.block.preimages.map Prod.fst).Nodup)
    (prior after : Store) (reads : visible prior after (writeBlockWithState x))
    (e : Entry) (member : e ∈ blockBatch x.block ptd) :
    after e.key = some e.value := by
  have ack := (batchAckIff x).mpr ⟨by simp [parent], written⟩
  specialize reads ack
  rw [batchAttempts, parent] at reads
  rw [reads e.key (by simpa using List.mem_map_of_mem (f := Entry.key) member)]
  exact installed prior _ e (distinctBatchKeys x.block ptd unique) member

theorem retainedTD (x : Input) (ptd : Nat) (parent : x.parentTD = some ptd)
    (written : x.batchFailed = false) (unique : (x.block.preimages.map Prod.fst).Nodup)
    (prior after : Store) (reads : visible prior after (writeBlockWithState x)) :
    after ⟨.td, some x.block.height, x.block.hash⟩ = some (x.block.difficulty + ptd) := by
  exact retainedValue x ptd parent written unique prior after reads
    ⟨⟨.td, some x.block.height, x.block.hash⟩, x.block.difficulty + ptd⟩ (by simp [exactBatch])

#print axioms otherKeys
#print axioms installed
#print axioms retainedValue
#print axioms retainedTD

end Ghost.Storage
