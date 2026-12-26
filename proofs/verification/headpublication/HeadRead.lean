import HeadMarkers

namespace Ghost.HeadPublication

theorem lookupWritten (s after : Store) (b : Block) (i : Index)
    (seen : Visible s after b i) (v : Valid b) (d : Content) (legacy : Bytes → Option Nat)
    (t : Nat) (member : t ∈ b.transactions) :
    txHeight after d legacy t = if b.head.number = 0 then none else some b.head.number := by
  obtain ⟨val, size⟩ := minimalWord _ v.1
  have short : (minimal b.head.number).length < 32 := by omega
  simp [txHeight, visibleTransactions s after b i seen t member,
    minimumNonempty _ v.1, short, val, Nat.mod_eq_of_lt v.1]

theorem legacyHash (s : Store) (d : Content) (legacy : Bytes → Option Nat) (t : Nat)
    (size : (s (.tx t)).length = 32) :
    txHeight s d legacy t = d.number (hashOf (s (.tx t))) := by
  simp [txHeight, size]

theorem legacyEntry (s : Store) (d : Content) (legacy : Bytes → Option Nat) (t : Nat)
    (size : 32 < (s (.tx t)).length) :
    txHeight s d legacy t = legacy (s (.tx t)) := by
  have h : (s (.tx t)).length ≠ 0 := by omega
  simp only [txHeight, if_neg h, if_neg (Nat.not_lt.mpr (Nat.le_of_lt size)), if_neg (Nat.ne_of_gt size)]

theorem noGenesisLookup (s after : Store) (b : Block) (i : Index)
    (seen : Visible s after b i) (v : Valid b) (d : Content) (ancient : Nat → Option Bytes)
    (legacy : Bytes → Option Nat) (t : Nat) (member : t ∈ b.transactions)
    (zero : b.head.number = 0) :
    readTransaction after d ancient legacy t = none := by
  rw [readTransaction, lookupWritten s after b i seen v d legacy t member, if_pos zero]
  rfl

theorem readWritten (s after : Store) (b : Block) (i : Index)
    (seen : Visible s after b i) (v : Valid b) (d : Content) (ancient : Nat → Option Bytes)
    (legacy : Bytes → Option Nat) (t : Nat) (member : t ∈ b.transactions)
    (nonzero : b.head.number ≠ 0) (present : b.head.hash ≠ 0)
    (live : ancient b.head.number = some []) (body : Nat)
    (loaded : d.body b.head.hash b.head.number = some body)
    (contents : d.transactions body = b.transactions) :
    readTransaction after d ancient legacy t =
      some ⟨b.head.hash, b.head.number, b.transactions.idxOf t⟩ := by
  simp [readTransaction, lookupWritten s after b i seen v d legacy t member,
    nonzero, canonicalFallback s after b i seen v ancient live, present, loaded, contents, member]

theorem firstMatching (before rest : List Nat) (t : Nat) (first : t ∉ before) :
    (before ++ t :: rest).idxOf t = before.length := by
  simp [List.idxOf_append, first]

theorem cachedFirst (v : Location) (raw : Option Location) (done : Option Bool) :
    lookup (some v) raw done = .found v := rfl

theorem coldHit (v : Location) (done : Option Bool) :
    lookup none (some v) done = .found v := rfl

theorem cacheFillIff (cached raw : Option Location) (v : Location) :
    cacheFill cached raw = some v ↔ cached = none ∧ raw = some v := by
  cases cached <;> simp [cacheFill]

theorem pendingOnly (cached raw : Option Location) (done : Option Bool) :
    lookup cached raw done = .indexing ↔ cached = none ∧ raw = none ∧ done = some false := by
  cases cached <;> cases raw <;> simp [lookup]

theorem missingOnly (cached raw : Option Location) (done : Option Bool) :
    lookup cached raw done = .missing ↔ cached = none ∧ raw = none ∧ done ≠ some false := by
  cases cached <;> cases raw <;> simp [lookup]

theorem headRead (s after : Store) (b : Block) (i : Index)
    (seen : Visible s after b i) (v : Valid b) (nonzero : b.head.hash ≠ 0)
    (d : Content) (h a : Nat) (n : d.number b.head.hash = some b.head.number)
    (hh : d.header b.head.hash b.head.number = some h)
    (body : d.body b.head.hash b.head.number = some a) :
    readHeadHeader after d = some h ∧ readHeadBlock after d = some (h, a) := by
  obtain ⟨header, _, block⟩ := readMarkers s after b i seen v
  simp [readHeadHeader, readHeadBlock, header, block, nonzero, n, hh, body]

theorem missingNumber (s : Store) (d : Content) (no : d.number (readBlockHash s) = none) :
    readHeadBlock s d = none := by
  simp [readHeadBlock, no]

theorem missingBody (s : Store) (d : Content) (n : Nat)
    (num : d.number (readBlockHash s) = some n) (miss : d.body (readBlockHash s) n = none) :
    readHeadBlock s d = none := by
  cases h : d.header (readBlockHash s) n <;> simp [readHeadBlock, num, h, miss]

theorem zeroSentinel (s : Store) (d : Content)
    (hh : readHeaderHash s = 0) (hb : readBlockHash s = 0) :
    readHeadHeader s d = none ∧ readHeadBlock s d = none := by
  simp [readHeadHeader, readHeadBlock, hh, hb]

#print axioms lookupWritten
#print axioms legacyHash
#print axioms legacyEntry
#print axioms noGenesisLookup
#print axioms readWritten
#print axioms firstMatching
#print axioms cachedFirst
#print axioms coldHit
#print axioms cacheFillIff
#print axioms pendingOnly
#print axioms missingOnly
#print axioms headRead
#print axioms missingNumber
#print axioms missingBody
#print axioms zeroSentinel

end Ghost.HeadPublication
