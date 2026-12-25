import RecoveredFile

namespace Ghost.Recovery

-- Finite transcripts record the reads before the final EOF. A successful
-- read with data has at least one byte. The list models the hasher input,
-- not a buffer retained by the client.
inductive ReadEvent where
  | piece (first : Nat) (tail : Bytes)
  | interrupted
  | failure

inductive ReadResult where
  | accepted (input : Bytes)
  | mismatch
  | failed
  deriving DecidableEq

def requestBytes (n : Nat) := min 8192 (max 1 n)

def feed (n : Nat) (input : Bytes) : List ReadEvent → ReadResult
  | [] => if n = 0 then .accepted input else .mismatch
  | .failure :: _ => .failed
  | .interrupted :: rest => feed n input rest
  | .piece first tail :: rest =>
    if tail.length < requestBytes n then
      if n = 0 then .mismatch
      else feed (n - (first :: tail).length) (input ++ (first :: tail)) rest
    else .failed

-- Independent file interpretation. Ignore interruptions, preserve chunk
-- order and reject a failed read or any piece larger than the buffer.
def streamBytes : List ReadEvent → Option Bytes
  | [] => some []
  | .failure :: _ => none
  | .interrupted :: rest => streamBytes rest
  | .piece first tail :: rest =>
    if tail.length < 8192 then (streamBytes rest).map ((first :: tail) ++ ·)
    else none

theorem readBounds (n : Nat) :
    1 ≤ requestBytes n ∧ requestBytes n ≤ 8192 ∧
    (n = 0 → requestBytes n = 1) ∧ (0 < n → requestBytes n ≤ n) := by
  unfold requestBytes
  omega

theorem remainingExact {n count : Nat} (nr : n < 2^64)
    (more : 0 < n) (positive : 0 < count) (ok : count ≤ requestBytes n) :
    n - count + count = n ∧ n - count < n ∧ n - count < 2^64 := by
  have := (readBounds n).2.2.2 more
  omega

theorem feedIff (n : Nat) (input output : Bytes) (steps : List ReadEvent) :
    feed n input steps = .accepted output ↔
      ∃ file, streamBytes steps = some file ∧ file.length = n ∧ output = input ++ file := by
  induction steps generalizing n input with
  | nil =>
    by_cases zero : n = 0 <;> simp [feed, streamBytes, zero, eq_comm]
  | cons step rest ih =>
    cases step with
    | failure => simp [feed, streamBytes]
    | interrupted => exact ih n input
    | piece first tail =>
      rw [feed, streamBytes]
      by_cases fit : tail.length < requestBytes n
      · have small : tail.length < 8192 := by unfold requestBytes at fit; omega
        rw [if_pos fit, if_pos small]
        by_cases zero : n = 0
        · rw [if_pos zero]
          cases streamBytes rest <;> simp [zero]
        · rw [if_neg zero, ih]
          cases streamBytes rest <;> simp [List.append_assoc]
          unfold requestBytes at fit
          omega
      · rw [if_neg fit]
        split
        · cases streamBytes rest <;> simp
          unfold requestBytes at fit
          omega
        · simp

def dataReads : List ReadEvent → Nat
  | [] => 0
  | .piece _ _ :: rest => dataReads rest + 1
  | _ :: rest => dataReads rest

-- Count nonempty reads separately from interrupted calls and the EOF probe.
theorem streamCost {steps : List ReadEvent} {f : Bytes} (ok : streamBytes steps = some f) :
    dataReads steps ≤ f.length ∧ f.length ≤ dataReads steps * 8192 := by
  induction steps generalizing f with
  | nil =>
    simp [streamBytes] at ok
    simp [dataReads, ← ok]
  | cons step rest ih =>
    cases step with
    | failure => simp [streamBytes] at ok
    | interrupted => exact ih ok
    | piece first tail =>
      rw [streamBytes] at ok
      split at ok
      · obtain ⟨bytes, valid, rfl⟩ := Option.map_eq_some_iff.mp ok
        have := ih valid
        simp only [dataReads, List.length_append, List.length_cons]
        omega
      · contradiction

def streamedInput (n : Nat) (events : List ReadEvent) :=
  feed n ((label.length :: label) ++ RootWire.idBytes n) events

-- The complete input to the hash agrees with the independent in-memory
-- specification, including the domain tag and the full eight-byte length.
theorem streamedIff (n : Nat) (steps : List ReadEvent) (output : Bytes) :
    streamedInput n steps = .accepted output ↔
      ∃ f, streamBytes steps = some f ∧ f.length = n ∧ output = fileInput f := by
  rw [streamedInput, feedIff]
  constructor
  · rintro ⟨f, bytes, rfl, rfl⟩
    exact ⟨f, bytes, rfl, List.append_assoc _ _ _⟩
  · rintro ⟨f, bytes, rfl, rfl⟩
    exact ⟨f, bytes, rfl, (List.append_assoc _ _ _).symm⟩

theorem unchangedFile {a b : List ReadEvent} {f : Bytes}
    (left : streamBytes a = some f) (right : streamBytes b = some f) :
    streamedInput f.length a = streamedInput f.length b := by
  exact ((streamedIff _ _ _).mpr ⟨f, left, rfl, rfl⟩).trans
    ((streamedIff _ _ _).mpr ⟨f, right, rfl, rfl⟩).symm

def readerMatches (K : Opening.Hash) (r : Record) (steps : List ReadEvent) :=
  ∃ input, streamedInput r.size steps = .accepted input ∧ r.fingerprint = K input

theorem readerMatchesIff (K : Opening.Hash) (r : Record) (steps : List ReadEvent) :
    readerMatches K r steps ↔
      ∃ f, streamBytes steps = some f ∧ matchesFile K r f := by
  constructor
  · rintro ⟨input, ok, hash⟩
    obtain ⟨f, bytes, len, rfl⟩ := (streamedIff _ _ _).mp ok
    exact ⟨f, bytes, len.symm, hash⟩
  · rintro ⟨f, bytes, len, hash⟩
    exact ⟨fileInput f, (streamedIff _ _ _).mpr ⟨f, bytes, len.symm, rfl⟩, hash⟩

-- The same authenticated record is assumed for both passes. As in the
-- existing file proof, fingerprint binding is a premise for these inputs.
theorem readerIdentity {K : Opening.Hash} {r : Record} {a b : List ReadEvent}
    {f g : Bytes} (first : readerMatches K r a) (second : readerMatches K r b)
    (fa : streamBytes a = some f) (gb : streamBytes b = some g)
    (bind : Opening.Agrees K (fileInput f) (fileInput g)) : f = g := by
  obtain ⟨x, xa, _, xhash⟩ := (readerMatchesIff _ _ _).mp first
  obtain ⟨y, yb, _, yhash⟩ := (readerMatchesIff _ _ _).mp second
  have ex : x = f := Option.some.inj (xa.symm.trans fa)
  have ey : y = g := Option.some.inj (yb.symm.trans gb)
  subst x y
  exact injective (bind (xhash.symm.trans yhash))

end Ghost.Recovery

#print axioms Ghost.Recovery.readBounds
#print axioms Ghost.Recovery.remainingExact
#print axioms Ghost.Recovery.feedIff
#print axioms Ghost.Recovery.streamCost
#print axioms Ghost.Recovery.streamedIff
#print axioms Ghost.Recovery.unchangedFile
#print axioms Ghost.Recovery.readerMatchesIff
#print axioms Ghost.Recovery.readerIdentity
