import EraFiles
import EraCounts

namespace Ghost.EraArchive
open Ghost.ReceiptImport

-- A separate observation per occurrence permits a later attempt to see
-- different backend state. A failed header aborts before the receipt call.
structure Attempt where
  chunk : Batch
  call : Calls
  headers : List Bool
  snap : Nat

def Accepted (a : Attempt) :=
  a.headers = List.replicate a.chunk.length true ∧ acknowledged a.call a.chunk a.snap

def DistinctOnStop (a : Attempt) :=
  (writeAncient a.call.ancient (payload a.chunk)).error = some .interrupted →
    (tips (payload a.chunk)).map Key.hash ≠ [a.snap]

def Prepared (a : Attempt) :=
  Proper a.chunk ∧ Admissible a.chunk ∧ DistinctOnStop a ∧ Accepted a

def logs (as : List Attempt) := as.flatMap (fun a => (stored a.call a.chunk).actions)
def dataRows (as : List Attempt) := as.flatMap (fun a => payload a.chunk)
def seedOf (a : Attempt) := genesisPrefix a.call.ancient (payload a.chunk)

def initialSeed : List Attempt → List Pair
  | [] => []
  | a :: _ => seedOf a

theorem callDone (a : Attempt) (h : Prepared a) :
    (writeAncient a.call.ancient (payload a.chunk)).error = none :=
  ((receiptAck _ _ h.2.1 _ h.2.2.1).mp h.2.2.2.2).1

theorem noSeed (a : Attempt) (above : ∀ p ∈ payload a.chunk, 1 < p.1.key.number) :
    seedOf a = [] := by
  unfold seedOf
  cases h : payload a.chunk with
  | nil => rfl
  | cons p ps =>
    rw [h] at above
    have gt := above p List.mem_cons_self
    simp [genesisPrefix, seed, show p.1.key.number ≠ 1 by omega]

theorem exactPiece (a : Attempt) (as : List Attempt) (h : Prepared a) :
    archive (logs (a :: as)) = seedOf a ++ payload a.chunk ++ archive (logs as) := by
  have entry := (storedPairs _ _ h.2.1 (callDone _ h)).1
  change archive ((stored a.call a.chunk).actions ++ logs as) = _
  unfold archive at entry ⊢
  rw [List.flatMap_append, entry]
  rfl

theorem aboveOne (as : List Attempt) (ok : ∀ a ∈ as, Prepared a)
    (gt : ∀ p ∈ dataRows as, 1 < p.1.key.number) :
    archive (logs as) = dataRows as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.forall_mem_cons.mp ok
    change ∀ p ∈ payload a.chunk ++ dataRows as, _ at gt
    have first := noSeed a (fun p hp => gt p (List.mem_append_left _ hp))
    rw [exactPiece a as ha, first, List.nil_append, ih hs (fun p hp => gt p (List.mem_append_right _ hp))]
    rfl

theorem singleSeed (as : List Attempt) (ok : ∀ a ∈ as, Prepared a)
    (ascending : (dataRows as).Pairwise earlier)
    (positive : ∀ p ∈ dataRows as, 0 < p.1.key.number) :
    archive (logs as) = initialSeed as ++ dataRows as := by
  cases as with
  | nil => rfl
  | cons a as =>
    obtain ⟨ha, hs⟩ := List.forall_mem_cons.mp ok
    change (payload a.chunk ++ dataRows as).Pairwise earlier at ascending
    change ∀ p ∈ payload a.chunk ++ dataRows as, _ at positive
    have later : ∀ p ∈ dataRows as, 1 < p.1.key.number := by
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (show payload a.chunk ≠ [] by
        simpa [payload] using ha.1.1)
      intro p hp
      have first := positive q (List.mem_append_left _ hq)
      have thenLater := (List.pairwise_append.mp ascending).2.2 q hq p hp
      unfold earlier at thenLater
      omega
    rw [exactPiece _ _ ha, aboveOne as hs later, List.append_assoc]
    rfl

theorem syncTotal (as : List Attempt) (ok : ∀ a ∈ as, Prepared a) :
    syncs (logs as) = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.forall_mem_cons.mp ok
    have sync := once a.call _ ha.1.1 ha.2.1 (callDone _ ha)
    have split : syncs (logs (a :: as)) = syncs (stored a.call a.chunk).actions + syncs (logs as) := by
      simp [syncs, logs]
    rw [split, sync, ih hs, List.length_cons, Nat.add_comm]

#print axioms callDone
#print axioms noSeed
#print axioms exactPiece
#print axioms aboveOne
#print axioms singleSeed
#print axioms syncTotal

end Ghost.EraArchive
