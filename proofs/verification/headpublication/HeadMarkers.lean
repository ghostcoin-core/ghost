import HeadBytes

namespace Ghost.HeadPublication

theorem entryOrder (b : Block) : (entries b).map Entry.key =
    [.header, .snap, .canonical b.head.number] ++ b.transactions.map Key.tx ++ [.block] := by
  simp [entries, Function.comp_def]

theorem entryCount (b : Block) : (entries b).length = b.transactions.length + 4 := by
  simp [entries]

theorem keysBounded (b : Block) (valid : Valid b) (i : Index)
    (e : Entry) (member : e ∈ pending b i) : inRange e.key := by
  simp [pending, entries] at member
  rcases member with rfl | rfl | rfl | ⟨t, ht, rfl⟩ | rfl | rfl
  · trivial
  · trivial
  · exact valid.1
  · exact valid.2.2 t ht
  · trivial
  · trivial

theorem transactionFold (s : Store) (v : Bytes) (ts : List Nat) (k : Key) :
    (ts.map (fun t => Entry.mk (.tx t) v)).foldl put s k =
      match k with
      | .tx t => if t ∈ ts then v else s k
      | _ => s k := by
  induction ts generalizing s with
  | nil => cases k <;> simp
  | cons a ts ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    cases k with
    | tx t => by_cases h : t ∈ ts <;> simp [h, put]
    | _ => simp [put]

def expected (s : Store) (b : Block) (i : Index) : Store
  | .header | .snap | .block => fixed 32 b.head.hash
  | .root => if i = .moved then fixed 8 b.head.number ++ fixed 32 b.head.hash else []
  | .canonical n => if n = b.head.number then fixed 32 b.head.hash else s (.canonical n)
  | .tx t => if t ∈ b.transactions then minimal b.head.number else s (.tx t)

-- Repeated transaction hashes all stage the same value. The formula
-- therefore applies without a distinctness assumption on transactions.
theorem afterBatch (s : Store) (b : Block) (i : Index) :
    install s (pending b i) = expected s b i := by
  funext k
  cases k <;> simp [pending, entries, install, List.foldl_append, put, transactionFold, expected]

-- No assertion about a failed write's visibility is made.
def Visible (s after : Store) (b : Block) (i : Index) : Prop :=
  ∀ k ∈ (pending b i).map Entry.key, after k = install s (pending b i) k

theorem visibleMarkers (s after : Store) (b : Block) (i : Index) (seen : Visible s after b i) :
    after .header = fixed 32 b.head.hash ∧ after .snap = fixed 32 b.head.hash ∧
    after .block = fixed 32 b.head.hash ∧ after (.canonical b.head.number) = fixed 32 b.head.hash := by
  simp only [Visible, afterBatch] at seen
  simp only [pending, List.map_append, entryOrder] at seen
  refine ⟨seen .header (by simp), seen .snap (by simp), seen .block (by simp), ?_⟩
  simpa only [expected, ↓reduceIte] using seen (.canonical b.head.number) (by simp)

theorem visibleTransactions (s after : Store) (b : Block) (i : Index)
    (seen : Visible s after b i) (t : Nat) (member : t ∈ b.transactions) :
    after (.tx t) = minimal b.head.number := by
  rw [seen _ (by simp [pending, entryOrder, member]), afterBatch]
  simp [expected, member]

theorem readSources (s : Store) :
    readHeaderHash s = hashOf (s .header) ∧ readSnapHash s = hashOf (s .snap) ∧
    readBlockHash s = hashOf (s .block) := by
  exact ⟨rfl, rfl, rfl⟩

theorem readMarkers (s after : Store) (b : Block) (i : Index)
    (seen : Visible s after b i) (v : Valid b) :
    readHeaderHash after = b.head.hash ∧ readSnapHash after = b.head.hash ∧
    readBlockHash after = b.head.hash := by
  obtain ⟨hh, hs, hb, _⟩ := visibleMarkers s after b i seen
  simp [readHeaderHash, readSnapHash, readBlockHash, hh, hs, hb, decodeHash _ v.2.1]

theorem canonicalFallback (s after : Store) (b : Block) (i : Index)
    (seen : Visible s after b i) (v : Valid b) (ancient : Nat → Option Bytes)
    (live : ancient b.head.number = some []) :
    canonical after ancient b.head.number = b.head.hash := by
  have val := (visibleMarkers s after b i seen).2.2.2
  simp [canonical, live, val, decodeHash _ v.2.1]

theorem ancientFirst (s : Store) (ancient : Nat → Option Bytes) (n : Nat)
    (data : Bytes) (nonempty : data ≠ []) (hit : ancient n = some data) :
    canonical s ancient n = hashOf data := by
  simp [canonical, hit, nonempty]

theorem noCallback (s : Store) (ancient : Nat → Option Bytes) (n : Nat)
    (miss : ancient n = none) : canonical s ancient n = 0 := by
  simp [canonical, miss]

theorem readRoot (s after : Store) (b : Block) (i : Index)
    (seen : Visible s after b i) (v : Valid b) :
    rootHead after = if i = .moved then some b.head else none := by
  rw [rootHead, seen .root (by simp [pending]), afterBatch, expected]
  by_cases h : i = .moved
  · have hi := fixedWidth 8 b.head.number
    have left := List.take_left (l₁ := fixed 8 b.head.number) (l₂ := fixed 32 b.head.hash)
    have right := List.drop_left (l₁ := fixed 8 b.head.number) (l₂ := fixed 32 b.head.hash)
    rw [hi] at left right
    simp [h, fixedWidth, left, right, roundTrip _ _ v.1, decodeHash _ v.2.1]
  · simp [h]

#print axioms entryOrder
#print axioms entryCount
#print axioms keysBounded
#print axioms transactionFold
#print axioms afterBatch
#print axioms visibleMarkers
#print axioms visibleTransactions
#print axioms readSources
#print axioms readMarkers
#print axioms canonicalFallback
#print axioms ancientFirst
#print axioms noCallback
#print axioms readRoot

end Ghost.HeadPublication
