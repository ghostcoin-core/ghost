import CodecInterval

namespace Ghost.EraCodec

-- Responses after seeking and after each 8-byte little-endian conversion.
-- Index deltas already carry the signed interpretation of the word.
structure Archive where
  seek : Except Fault Int
  word : Int → Except Fault Nat
  offset : Int → Except Fault Int

structure Metadata where
  bytes : Int
  start : Nat
  count : Nat
  deriving DecidableEq

-- The numeric tags for locally constructed errors are abstract. The
-- observations distinguish exact EOF from every other failure.
structure Failures where
  short : Fault
  count : Fault
  overflow : Fault
  outside : Fault
  relative : Fault

def readMetadata (a : Archive) (e : Failures) : Except Fault Metadata :=
  match a.seek with
  | .error f => .error f
  | .ok bytes =>
    if shortFile bytes then .error e.short else
    match a.word (bytes-8) with
    | .error f => .error f
    | .ok count =>
      if badCount count then .error e.count else
      if shortIndex bytes count then .error e.short else
      match a.word (startWord bytes count) with
      | .error f => .error f
      | .ok start =>
        if tooHigh start count then .error e.overflow else .ok ⟨bytes,start,count⟩

theorem metadataSuccess (a : Archive) (e : Failures) (m : Metadata) :
    readMetadata a e = .ok m ↔
      a.seek = .ok m.bytes ∧ a.word (m.bytes-8) = .ok m.count ∧
      a.word (startWord m.bytes m.count) = .ok m.start ∧
      admitted m.bytes m.start m.count = true := by
  rcases m with ⟨bytes,start,count⟩
  unfold readMetadata
  simp only [admitted, Bool.and_eq_true, Bool.not_eq_true']
  split
  · simp_all
  · rename_i size hs
    simp only [hs, Except.ok.injEq]
    constructor
    · intro got
      repeat' first | contradiction | split at got
      cases got
      simp_all
    · rintro ⟨rfl,hc,hst,⟨⟨hfile,hcount⟩,hindex⟩,hrange⟩
      simp [hc,hst,hfile,hcount,hindex,hrange]

-- Once an owned file is open, a close attempt never replaces the error
-- returned from From, even if that close reports its own failure.
def openResult (a : Archive) (e : Failures) (owned : Bool) : Except Fault Metadata × Bool :=
  let result := readMetadata a e
  (result, closeOn owned result.toOption.isSome)

theorem openFailed (a : Archive) (e : Failures) (owned : Bool) (f : Fault)
    (bad : readMetadata a e = .error f) : openResult a e owned = (.error f,owned) := by
  simp [openResult,bad,Except.toOption,closeOn]

theorem openSuccess (a : Archive) (e : Failures) (owned : Bool) (m : Metadata)
    (ok : readMetadata a e = .ok m) : openResult a e owned = (.ok m,false) := by
  simp [openResult,ok,Except.toOption,closeOn]

def readOffset (a : Archive) (e : Failures) (m : Metadata) (n : Nat) : Except Fault Int :=
  if !contains m.start m.count n then .error e.outside else
  let base := indexBase m.bytes m.count
  match a.offset (indexWord m.bytes m.start m.count n) with
  | .error f => .error f
  | .ok delta =>
    if invalidRelative base delta then .error e.relative else .ok (base + delta)

theorem outsideRejected (a : Archive) (e : Failures) (m : Metadata) (n : Nat)
    (outside : n < m.start ∨ m.start+m.count ≤ n) :
    readOffset a e m n = .error e.outside := by
  have stop := (exactStop m.start m.count n).2 outside
  simp [readOffset, show (!contains m.start m.count n) = true from stop]

theorem offsetSuccess (a : Archive) (e : Failures) (m : Metadata) (n : Nat) (off : Int) :
    readOffset a e m n = .ok off ↔
      (m.start ≤ n ∧ n < m.start+m.count) ∧
      a.offset (indexWord m.bytes m.start m.count n) = .ok (off-indexBase m.bytes m.count) ∧
      0 ≤ off ∧ off+8 ≤ indexBase m.bytes m.count := by
  rw [←exactMembership]
  cases mem : contains m.start m.count n with
  | false => simp [readOffset,mem]
  | true =>
    cases slot : a.offset (indexWord m.bytes m.start m.count n) with
    | error f => simp [readOffset,mem,slot]
    | ok delta =>
      simp [readOffset,mem,slot,invalidRelative]
      split <;> simp <;> omega

theorem metadataIO (a : Archive) (e : Failures) (f : Fault)
    (failure : a.seek = .error f ∨ ∃ bytes, a.seek = .ok bytes ∧ shortFile bytes = false ∧
      (a.word (bytes-8) = .error f ∨ ∃ count, a.word (bytes-8) = .ok count ∧
        badCount count = false ∧ shortIndex bytes count = false ∧
        a.word (startWord bytes count) = .error f)) :
    readMetadata a e = .error f := by
  rcases failure with seek | ⟨bytes,seek,room,failed⟩
  · simp [readMetadata,seek]
  rcases failed with countError | ⟨count,got,limit,index,startError⟩
  · simp [readMetadata,seek,room,countError]
  · simp [readMetadata,seek,room,got,limit,index,startError]

theorem offsetIO (a : Archive) (e : Failures) (m : Metadata) (n : Nat) (f : Fault)
    (inside : m.start ≤ n ∧ n < m.start+m.count)
    (failure : a.offset (indexWord m.bytes m.start m.count n) = .error f) :
    readOffset a e m n = .error f := by
  simp [readOffset,(exactMembership _ _ _).2 inside,failure]

-- GetBlockByNumber previously applied its own wrapped guard before
-- reading the signed relative offset. Compare up to the first header.
def wrappedLookup (a : Archive) (e : Failures) (m : Metadata) (n : Nat) : Except Fault Int :=
  if m.start > n ∨ (m.start+m.count)%modulus ≤ n then .error e.outside else
  match a.offset (indexWord m.bytes m.start m.count n) with
  | .error f => .error f
  | .ok delta => .ok (indexBase m.bytes m.count + delta)

theorem ordinaryLookup (a : Archive) (e : Failures) (m : Metadata) (n : Nat)
    (ordinary : m.start + m.count < modulus)
    (valid : m.start ≤ n → n < m.start + m.count →
      ∀ delta, a.offset (indexWord m.bytes m.start m.count n) = .ok delta →
        0 ≤ indexBase m.bytes m.count + delta ∧
        indexBase m.bytes m.count + delta + 8 ≤ indexBase m.bytes m.count) :
    readOffset a e m n = wrappedLookup a e m n := by
  unfold wrappedLookup
  rw [Nat.mod_eq_of_lt ordinary]
  split
  · exact outsideRejected a e m n (by omega)
  · have inside : m.start ≤ n ∧ n < m.start+m.count := by omega
    cases slot : a.offset (indexWord m.bytes m.start m.count n) with
    | error f => exact offsetIO _ _ _ _ _ inside slot
    | ok delta =>
      have safe := (exactRelative _ _).2 (valid inside.1 inside.2 delta slot)
      simp [readOffset,(exactMembership _ _ _).2 inside,slot,safe]

theorem lastLookup (a : Archive) (e : Failures) (m : Metadata) (off : Int)
    (last : m.start + m.count = modulus) (pos : 0 < m.count)
    (slot : a.offset (indexWord m.bytes m.start m.count (modulus-1)) =
      .ok (off-indexBase m.bytes m.count))
    (valid : 0 ≤ off ∧ off+8 ≤ indexBase m.bytes m.count) :
    wrappedLookup a e m (modulus-1) = .error e.outside ∧
    readOffset a e m (modulus-1) = .ok off := by
  constructor
  · simp [wrappedLookup,last]
  · apply (offsetSuccess _ _ _ _ _).2
    exact ⟨by omega,slot,valid⟩

#print axioms metadataSuccess
#print axioms openFailed
#print axioms openSuccess
#print axioms outsideRejected
#print axioms offsetSuccess
#print axioms metadataIO
#print axioms offsetIO
#print axioms ordinaryLookup
#print axioms lastLookup

end Ghost.EraCodec
