import EraComplete

namespace Ghost.EraArchive
open Ghost.ReceiptImport

def headersReady (a : Attempt) :=
  a.headers == List.replicate a.chunk.length true

def finished (a : Attempt) :=
  headersReady a && (stored a.call a.chunk).error.isNone &&
    ((tips (payload a.chunk)).map Key.hash == [a.snap])

-- The returned list records receipt attempts, including the first failed
-- receipt call, but excluding the chunk if inserting a header failed.
def attempted : List Attempt → List Attempt
  | [] => []
  | a :: as =>
    if headersReady a then a :: (if finished a then attempted as else []) else []

theorem completedIff (a : Attempt) : finished a = true ↔ Accepted a := by
  simp [finished, headersReady, Accepted, acknowledged, and_assoc]

theorem throughPrefix (prior later : List Attempt)
    (done : ∀ a ∈ prior, Accepted a) :
    attempted (prior ++ later) = prior ++ attempted later := by
  induction prior with
  | nil => rfl
  | cons a prior ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp done
    have header : headersReady a = true := beq_iff_eq.mpr first.1
    rw [List.cons_append, attempted, if_pos header, if_pos ((completedIff _).mpr first),
      ih rest, List.cons_append]

theorem stopAtHeader (prior : List Attempt) (a : Attempt) (later : List Attempt)
    (done : ∀ b ∈ prior, Accepted b)
    (bad : a.headers ≠ List.replicate a.chunk.length true) :
    attempted (prior ++ a :: later) = prior := by
  rw [throughPrefix _ _ done, attempted, if_neg (by simpa [headersReady] using bad), List.append_nil]

theorem stopAtReceipt (prior : List Attempt) (a : Attempt) (later : List Attempt)
    (done : ∀ b ∈ prior, Accepted b)
    (headers : a.headers = List.replicate a.chunk.length true)
    (bad : ¬ acknowledged a.call a.chunk a.snap) :
    attempted (prior ++ a :: later) = prior ++ [a] := by
  have stop : finished a ≠ true := fun ok => bad ((completedIff a).mp ok).2
  rw [throughPrefix _ _ done, attempted, if_pos (show headersReady a = true from beq_iff_eq.mpr headers), if_neg stop]

theorem staleHead (a : Attempt) (valid : Admissible a.chunk)
    (fresh : DistinctOnStop a)
    (stop : (writeAncient a.call.ancient (payload a.chunk)).error = some .interrupted) :
    (stored a.call a.chunk).error = none ∧ ¬ acknowledged a.call a.chunk a.snap :=
  ⟨(reportedSuccess _ _ valid).mpr (.inr stop), fun ok => fresh stop ok.2⟩

theorem failedSync (c : Calls) (xs : Batch) (h : Admissible xs) (p : Pair) (ps : List Pair)
    (eq : payload xs = p :: ps) (seededOK : seeded c.ancient p)
    (known : (ps.getLast?.getD p).1.access.header = true)
    (total : c.ancient.hasTotal = true) (appended : c.ancient.appendError = none)
    (e : Fault) (failed : c.ancient.syncError = some e) :
    (writeAncient c.ancient (payload xs)).error = some e ∧
    published (stored c xs).actions = [] ∧ syncs (stored c xs).actions = 1 := by
  rw [storedActions _ _ h, eq, afterGenesis _ _ _ seededOK, syncFailure _ _ _ _ known total appended e failed]
  cases start : seed c.ancient p <;>
    simp [before, published, seedActions, genesisWrite, syncs, start]

theorem failedWrite (a : Attempt) (valid : Admissible a.chunk) (fresh : DistinctOnStop a)
    (err : (writeAncient a.call.ancient (payload a.chunk)).error ≠ none) :
    ¬ acknowledged a.call a.chunk a.snap :=
  fun ack => err ((receiptAck _ _ valid _ fresh).mp ack).1

theorem successfulCalls (ops : List Attempt) (ok : ∀ a ∈ ops, Accepted a) :
    attempted ops = ops := by simpa [attempted] using throughPrefix ops [] ok

#print axioms completedIff
#print axioms throughPrefix
#print axioms stopAtHeader
#print axioms stopAtReceipt
#print axioms staleHead
#print axioms failedSync
#print axioms failedWrite
#print axioms successfulCalls

end Ghost.EraArchive
