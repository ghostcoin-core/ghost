import EraStored

namespace Ghost.EraArchive
open Ghost.ReceiptImport

-- Each file is a sequence the iterator actually returned. These fields
-- record the independently checked digest, index read and entry count.
structure Input where
  digest : Bool
  complete : Bool
  count : Nat
  rows : List Row

def openFile (file : Nat) (c : Cursor) (a : Input) :=
  a.digest = true ∧ 0 < a.count ∧ a.count ≤ fileCap ∧
    a.complete = true ∧ a.rows.length = a.count ∧
    Decoded a.rows ∧ checked file 0 c a.rows

def sequence : Nat → Cursor → List Input → Prop
  | _, _, [] => True
  | f, c, a :: rest => openFile f c a ∧ sequence (f+1) (ending c a.rows) rest

def groups (as : List Input) := as.map (fun a => records a.rows)

theorem eachFile (f : Nat) (c : Cursor) (as : List Input) (ok : sequence f c as) :
    ∀ xs ∈ groups as, Admissible xs := by
  induction as generalizing f c with
  | nil => simp [groups]
  | cons a as ih =>
    obtain ⟨⟨_, _, _, _, _, d, h⟩, rest⟩ := ok
    exact List.forall_mem_cons.mpr ⟨fromFile _ _ _ h d, ih _ _ rest⟩

theorem withTail (f j : Nat) (c : Cursor) (rs : List Row) (ok : checked f j c rs)
    (dec : Decoded rs) (prev : Option Block) (i : Nat)
    (known : ∀ a, prev = some a → a.key = c.last) (xs : List Pair)
    (cont : ∀ next k, (∀ a, next = some a → a.key = (ending c rs).last) →
       validate next k xs = none) :
    validate prev i (payload (records rs) ++ xs) = none := by
  induction rs generalizing j c prev i with
  | nil => exact cont _ _ known
  | cons r rs ih =>
    obtain ⟨h, rest⟩ := ok
    obtain ⟨⟨here, tx⟩, tail⟩ := List.forall_mem_cons.mp dec
    by_cases zero : r.entry.pair.1.key.number = 0
    · have same : advance c r = c := if_pos zero
      have held : ∀ a, prev = some a → a.key = (advance c r).last := by rw [same]; exact known
      simpa [payload, records, zero] using ih _ _ rest tail prev i held cont
    · have eq : payload (records (r :: rs)) = r.entry.pair :: payload (records rs) := by
        simp [payload, records, zero]
      have localRun := checkedRows f j c (r :: rs) ⟨h, rest⟩ dec prev i known
      rw [eq, checkedStep] at localRun
      rw [eq, List.cons_append, checkedStep]
      refine ⟨localRun.1, tx, ih _ _ rest tail _ _ ?_ cont⟩
      intro a ha
      cases ha
      simp [advance, zero]

theorem acrossFiles (f : Nat) (c : Cursor) (as : List Input) (ok : sequence f c as)
    (prev : Option Block) (i : Nat) (known : ∀ a, prev = some a → a.key = c.last) :
    validate prev i (payload (groups as).flatten) = none := by
  induction as generalizing f c prev i with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨⟨_, _, _, _, _, d, h⟩, rest⟩ := ok
    change validate prev i (payload (records a.rows ++ (groups as).flatten)) = none
    rw [payload, List.map_append]
    exact withTail _ _ _ _ h d _ _ known _ (ih _ _ rest)

theorem entireSequence (f : Nat) (c : Cursor) (as : List Input) (ok : sequence f c as) :
    Admissible (groups as).flatten := by
  refine ⟨acrossFiles f c as ok none 0 (by simp), ?_⟩
  intro p hp
  obtain ⟨e, existsAt, rfl⟩ := List.mem_map.mp hp
  obtain ⟨xs, file, member⟩ := List.mem_flatten.mp existsAt
  exact (eachFile f c as ok xs file).2 _ (List.mem_map.mpr ⟨e, member, rfl⟩)

theorem ascending (f : Nat) (c : Cursor) (as : List Input) (ok : sequence f c as) :
    ((files (groups as)).map payload).flatten.Pairwise earlier := by
  rw [allPayloads]
  exact increasing _ _ _ (entireSequence _ _ _ ok).1

theorem allPositive (as : List Input) : ∀ p ∈ payload (groups as).flatten, 0 < p.1.key.number := by
  intro p hp
  obtain ⟨e, existsAt, rfl⟩ := List.mem_map.mp hp
  obtain ⟨xs, file, member⟩ := List.mem_flatten.mp existsAt
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp file
  obtain ⟨r, keep, rfl⟩ := List.mem_map.mp member
  exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp keep).2)

#print axioms eachFile
#print axioms withTail
#print axioms acrossFiles
#print axioms entireSequence
#print axioms ascending
#print axioms allPositive

end Ghost.EraArchive
