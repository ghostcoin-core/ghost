import ReceiptImportCold
import ReceiptImportHead

namespace Ghost.ReceiptImport

def seed (c : Ancient) (p : Pair) := decide (p.1.key.number = 1 ∧ c.frozen = 0)

def genesisWrite (c : Ancient) : Event :=
  .freeze [⟨(c.genesis, []), c.genesis.difficulty⟩]

def seedActions (c : Ancient) (p : Pair) : List Event :=
  if seed c p then [genesisWrite c] else []

def seeded (c : Ancient) (p : Pair) := seed c p = true → c.genesisError = none

theorem genesisIff (c : Ancient) (p : Pair) :
    seed c p = true ↔ p.1.key.number = 1 ∧ c.frozen = 0 := by
  simp [seed]

theorem failedGenesis (c : Ancient) (p : Pair) (ps : List Pair) (e : Fault)
    (start : seed c p = true) (err : c.genesisError = some e) :
    writeAncient c (p :: ps) = ⟨0, some e, [genesisWrite c]⟩ := by
  rw [writeAncient, if_pos ((genesisIff c p).mp start)]
  simp [err, genesisWrite, attempt]

theorem afterGenesis (c : Ancient) (p : Pair) (ps : List Pair) (ready : seeded c p) :
    writeAncient c (p :: ps) = before (seedActions c p)
      (appendAncient c p ps (ps.getLast?.getD p)) := by
  cases start : seed c p with
  | true =>
    rw [writeAncient, if_pos ((genesisIff c p).mp start)]
    simp [ready start, attempt, seedActions, start, genesisWrite]
  | false =>
    have skip : ¬(p.1.key.number = 1 ∧ c.frozen = 0) := by
      rw [← genesisIff, start]
      decide
    rw [writeAncient, if_neg skip]
    simp [seedActions, start, before]

theorem missingAncient (c : Ancient) (p : Pair) (ps : List Pair) (ready : seeded c p)
    (last : Pair) (tip : ps.getLast?.getD p = last) (no : last.1.access.header = false) :
    writeAncient c (p :: ps) = ⟨ps.length, some (.missing last.1.key), seedActions c p⟩ := by
  simp [afterGenesis c p ps ready, tip, appendAncient, no, fail, before]

theorem missingTotal (c : Ancient) (p : Pair) (ps : List Pair) (last : Pair)
    (known : last.1.access.header = true) (absent : c.hasTotal = false) :
    appendAncient c p ps last = fail .noTotal := by
  simp [appendAncient, known, absent]

theorem appendFailure (c : Ancient) (p : Pair) (ps : List Pair) (last : Pair)
    (known : last.1.access.header = true) (total : c.hasTotal = true) (e : Fault) (err : c.appendError = some e) :
    appendAncient c p ps last = ⟨0, some e, [.freeze (rows p ps c.firstTD)]⟩ := by
  simp [appendAncient, known, total, attempt, err]

theorem syncFailure (c : Ancient) (p : Pair) (ps : List Pair) (last : Pair)
    (known : last.1.access.header = true) (total : c.hasTotal = true) (written : c.appendError = none)
    (e : Fault) (err : c.syncError = some e) :
    appendAncient c p ps last = ⟨0, some e, [.freeze (rows p ps c.firstTD), .sync]⟩ := by
  simp [appendAncient, known, total, written, err, attempt, before]

def checkpoint (c : Ancient) (p : Pair) (ps : List Pair) (tip : Key) :=
  seedActions c p ++ [Event.freeze (rows p ps c.firstTD), .sync, .previous c.previousSnap] ++
    (updateHead c.choice tip).actions

def synced (c : Ancient) (p last : Pair) :=
  seeded c p ∧ last.1.access.header = true ∧ c.hasTotal = true ∧ c.appendError = none ∧ c.syncError = none

theorem refusedHead (c : Ancient) (p : Pair) (ps : List Pair) (last : Pair)
    (tip : ps.getLast?.getD p = last) (ready : synced c p last)
    (no : ¬canAdvance c.choice last.1.key) :
    writeAncient c (p :: ps) = ⟨0, some .side,
      checkpoint c p ps last.1.key ++ [.truncate (successor c.previousSnap) c.truncateError]⟩ := by
  obtain ⟨gen, known, total, written, synced⟩ := ready
  have rejected : (updateHead c.choice last.1.key).published = false := by
    cases e : (updateHead c.choice last.1.key).published
    · rfl
    · exact False.elim (no ((publishIff _ _).mp e))
  simp [afterGenesis c p ps gen, tip, appendAncient, known, total, written, synced, attempt,
    before, afterSync, rejected, checkpoint]

theorem acceptedHead (c : Ancient) (p : Pair) (ps : List Pair) (last : Pair)
    (tip : ps.getLast?.getD p = last) (ready : synced c p last)
    (advance : canAdvance c.choice last.1.key) :
    writeAncient c (p :: ps) = ⟨0, c.cleanupError,
      checkpoint c p ps last.1.key ++ [.cleanup (cleanup (p :: ps) c.hashes)]⟩ := by
  obtain ⟨gen, known, total, written, synced⟩ := ready
  have yes := (publishIff _ _).mpr advance
  cases err : c.cleanupError <;>
    simp [afterGenesis c p ps gen, tip, appendAncient, known, total, written, synced, attempt,
      before, afterSync, yes, checkpoint, err, ok]

-- A cleanup error is returned after publication, with no truncation request.
theorem cleanupAfterHead (c : Ancient) (p : Pair) (ps : List Pair) (last : Pair)
    (tip : ps.getLast?.getD p = last) (ready : synced c p last)
    (advance : canAdvance c.choice last.1.key) :
    published (writeAncient c (p :: ps)).actions = [last.1.key] := by
  rw [acceptedHead c p ps last tip ready advance]
  cases h : seed c p <;>
    simp [checkpoint, advanced _ _ advance, seedActions, genesisWrite, h, published]

theorem ancientSuccessIff (c : Ancient) (p : Pair) (ps : List Pair) (last : Pair)
    (tip : ps.getLast?.getD p = last) :
    (writeAncient c (p :: ps)).error = none ↔
      synced c p last ∧ canAdvance c.choice last.1.key ∧ c.cleanupError = none := by
  by_cases start : seeded c p
  · cases known : last.1.access.header with
    | false =>
      simp [missingAncient c p ps start last tip known, synced, known]
    | true =>
      cases total : c.hasTotal with
      | false => simp [afterGenesis c p ps start, tip, missingTotal c p ps last known total,
          before, fail, synced, total]
      | true =>
        cases written : c.appendError with
        | some e =>
          simp [afterGenesis c p ps start, tip, appendFailure c p ps last known total e written,
            before, synced, written]
        | none =>
          cases done : c.syncError with
          | some e =>
            simp [afterGenesis c p ps start, tip, syncFailure c p ps last known total written e done,
              before, synced, done]
          | none =>
            have ready : synced c p last := ⟨start, known, total, written, done⟩
            by_cases advance : canAdvance c.choice last.1.key
            · simp [acceptedHead c p ps last tip ready advance, ready, advance]
            · simp [refusedHead c p ps last tip ready advance, advance]
  · have bad := start
    simp only [seeded, not_imp] at bad
    obtain ⟨e, err⟩ := Option.ne_none_iff_exists'.mp bad.2
    simp [failedGenesis c p ps e bad.1 err, synced, start]

theorem attemptIndex (op : Event) (err : Option Fault) (r : Result) (h : r.index = 0) :
    (attempt op err r).index = 0 := by
  cases err <;> simp [attempt, before, h]

-- If a nonzero index escapes the archive writer it must name the last
-- header in that prefix. Batch-wide errors still report zero.
def located (xs : List Pair) (r : Result) :=
  r.index = 0 ∨ ∃ p, xs[r.index]? = some p ∧ p.1.access.header = false ∧
    r.error = some (.missing p.1.key)

theorem lastPosition (p : Pair) (ps : List Pair) :
    (p :: ps)[ps.length]? = some (ps.getLast?.getD p) := by
  have len : (p :: ps).length - 1 = ps.length := by simp
  rw [← len, ← List.getLast?_eq_getElem?]
  cases ps <;> simp
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  rfl

theorem ancientIndex (c : Ancient) (xs : List Pair) :
    located xs (writeAncient c xs) := by
  cases xs with
  | nil => exact .inl rfl
  | cons p ps =>
    by_cases gen : seeded c p
    · let last := ps.getLast?.getD p
      cases h : last.1.access.header with
      | false =>
        rw [missingAncient c p ps gen last rfl h]
        exact .inr ⟨last, lastPosition p ps, h, rfl⟩
      | true =>
        left
        rw [afterGenesis c p ps gen]
        change (appendAncient c p ps last).index = 0
        simp only [appendAncient, h, Bool.not_true, Bool.false_eq_true, if_false]
        split
        · rfl
        · apply attemptIndex
          apply attemptIndex
          simp only [afterSync, before]
          split
          · rfl
          · apply attemptIndex
            rfl
    · simp only [seeded, not_imp] at gen
      obtain ⟨e, err⟩ := Option.ne_none_iff_exists'.mp gen.2
      rw [failedGenesis c p ps e gen.1 err]
      exact .inl rfl

#print axioms attemptIndex
#print axioms genesisIff
#print axioms failedGenesis
#print axioms afterGenesis
#print axioms missingAncient
#print axioms appendFailure
#print axioms syncFailure
#print axioms refusedHead
#print axioms acceptedHead
#print axioms cleanupAfterHead
#print axioms ancientSuccessIff
#print axioms ancientIndex

#print axioms missingTotal
#print axioms lastPosition

end Ghost.ReceiptImport
