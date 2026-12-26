import EraContiguous

namespace Ghost.EraArchive
open Ghost.ReceiptImport

def syncs (events : List Event) := (events.filter fun e => match e with
  | .sync => true
  | _ => false).length

def acknowledged (c : Calls) (xs : Batch) (hash : Nat) : Prop :=
  (stored c xs).error = none ∧ (tips (payload xs)).map Key.hash = [hash]

theorem onlyAncient (c : Calls) (xs : Batch) (h : Admissible xs) :
    stored c xs = guarded (handle (writeAncient c.ancient (payload xs)) (ok [])) := by
  unfold stored
  dsimp only
  rw [downloaderCall, validRun _ _ h.1]
  dsimp only
  rw [entireArchive xs h, noLive xs h]
  rfl

theorem storedActions (c : Calls) (xs : Batch) (h : Admissible xs) :
    (stored c xs).actions =
      .enter :: ((writeAncient c.ancient (payload xs)).actions ++ [.leave]) := by
  rw [onlyAncient c xs h]
  cases status : (writeAncient c.ancient (payload xs)).error with
  | none => simp [guarded, handle, status, before, ok]
  | some e =>
    by_cases interrupted : e = .interrupted <;> simp [guarded, handle, status, interrupted, ok]

theorem reportedSuccess (c : Calls) (xs : Batch) (h : Admissible xs) :
    (stored c xs).error = none ↔
      (writeAncient c.ancient (payload xs)).error = none ∨
      (writeAncient c.ancient (payload xs)).error = some .interrupted := by
  rw [onlyAncient c xs h]
  cases status : (writeAncient c.ancient (payload xs)).error with
  | none => simp [guarded, handle, status, before, ok]
  | some e =>
    by_cases interrupted : e = .interrupted <;> simp [guarded, handle, status, interrupted, ok]

theorem receiptAck (c : Calls) (xs : Batch) (h : Admissible xs) (hash : Nat)
    (fresh : (writeAncient c.ancient (payload xs)).error = some .interrupted →
      (tips (payload xs)).map Key.hash ≠ [hash]) :
    acknowledged c xs hash ↔ (writeAncient c.ancient (payload xs)).error = none ∧
      (tips (payload xs)).map Key.hash = [hash] := by
  rw [acknowledged, reportedSuccess c xs h]
  exact ⟨fun ⟨report, head⟩ => ⟨report.resolve_right (fun e => fresh e head), head⟩,
    fun ⟨done, head⟩ => ⟨Or.inl done, head⟩⟩

theorem storedPairs (c : Calls) (xs : Batch) (h : Admissible xs)
    (ready : (writeAncient c.ancient (payload xs)).error = none) :
    let as := (stored c xs).actions
    archive as = genesisPrefix c.ancient (payload xs) ++ payload xs ∧
      ignored as = [] ∧ committed as = [] ∧ published as = tips (payload xs) := by
  rw [storedActions c xs h]
  simpa [archive, ignored, committed, published] using ancientTrace _ _ ready

theorem once (c : Calls) (xs : Batch) (ne : xs ≠ []) (h : Admissible xs)
    (ready : (writeAncient c.ancient (payload xs)).error = none) :
    syncs (stored c xs).actions = 1 := by
  rw [storedActions c xs h]
  cases xs with
  | nil => contradiction
  | cons e es =>
    simp only [payload, List.map_cons] at ready ⊢
    obtain ⟨done, chosen, _⟩ := (ancientSuccessIff _ _ _ _ rfl).mp ready
    rw [acceptedHead _ _ _ _ rfl done chosen, checkpoint, advanced _ _ chosen]
    cases start : seed c.ancient e.pair <;>
      simp [syncs, seedActions, genesisWrite, start]

#print axioms onlyAncient
#print axioms storedActions
#print axioms reportedSuccess
#print axioms receiptAck
#print axioms storedPairs
#print axioms once

end Ghost.EraArchive
