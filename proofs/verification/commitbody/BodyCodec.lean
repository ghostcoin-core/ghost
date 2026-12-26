import ExtractedRust
import ExtractedGo

namespace Ghost.CommitBody
open Opening

theorem layouts :
    rustSize = 446 ∧ goSize = 446 ∧ rustVersion = [0,3] ∧
    rustVersion = fixed 2 commitVersion ∧ rustVersion = fixed 2 goVersion ∧
    rustCoinEntry = commitEntry ∧ rustDataEntry = dataEntry ∧
    goCoinEntry = commitEntry ∧ goDataEntry = dataEntry := by decide +kernel

theorem typedWidths (d : Deposit) : Sized (fields d) := by
  simp only [Sized, fields, rawBytes, List.length_ofFn]
  decide +kernel

theorem rustCopiesFit {p : Parts} (h : Sized p) : fits rustSize (rustCopies p) := by
  obtain ⟨f,s,n,t⟩ := h
  simp only [rustSize, rustCopies, fits, f, s, n, t]
  decide +kernel

theorem layout (p : Parts) :
    rustPayload p = [0,3] ++ p.fp ++ p.salt ++ p.note ++ p.tag := by
  simp [rustPayload, flatten, rustCopies, rustVersion]

theorem payloadWidth {p : Parts} (h : Sized p) : (rustPayload p).length = 446 := by
  obtain ⟨f,s,n,t⟩ := h
  rw [layout]
  simp only [List.length_append, f, s, n, t]
  decide +kernel

theorem preparedBytes (d : Deposit) : rustPayload (fields d) = d.payload := by
  rw [layout]
  rfl

theorem goEncoder {p : Parts} (h : Sized p) :
    goWrite p = if nonzero p.tag then some (rustPayload p) else none := by
  obtain ⟨_,s,n,t⟩ := h
  rw [layout]
  cases e : nonzero p.tag <;> simp [goWrite, s, n, t, e, show fixed 2 goVersion = [0,3] by decide]

theorem sliceEq {a b c : Wire} {lo hi : Nat} (left : a.length = lo)
    (count : b.length = hi - lo) : piece (a ++ b ++ c) lo hi = b := by
  unfold piece
  rw [List.append_assoc, ← count, ← left, List.drop_left, List.take_left]

theorem roundTrip {p : Parts} (h : Sized p) : goFields (rustPayload p) = p := by
  obtain ⟨f,s,n,t⟩ := h
  unfold goFields
  rw [payloadWidth ⟨f,s,n,t⟩, layout]
  have a : ([0,3] ++ p.fp).length = 34 := by simp [f]
  have b : ([0,3] ++ p.fp ++ p.salt).length = 50 := by rw [List.length_append,a,s]
  have c : ([0,3] ++ p.fp ++ p.salt ++ p.note).length = 430 := by rw [List.length_append,b,n]
  have hf := sliceEq (c := p.salt ++ p.note ++ p.tag) (lo := 2) (hi := 34)
    (a := [0,3]) rfl (b := p.fp) f
  have hs := sliceEq (c := p.note ++ p.tag) (hi := 50) a (b := p.salt) s
  have hn := sliceEq (c := p.tag) (hi := 430) b (b := p.note) n
  have ht := sliceEq (c := []) (hi := 446) c (b := p.tag) t
  simp only [List.append_assoc, List.append_nil] at hf hs hn ht ⊢
  rw [hf,hs,hn,ht]

theorem noteRoundTrip {p : Parts} (h : Sized p) : rustNote (rustPayload p) = p.note :=
  congrArg Parts.note (roundTrip h)

theorem frameIff (w : Wire) :
    goFrame w = true ↔ w.length = 446 ∧ w.take 2 = [0,3] := by
  match w with
  | [] | [_] => simp [goFrame, goSize]
  | a :: b :: rest =>
    simp [goFrame, goSize, goVersion, unsigned16]
    omega

theorem frameBuilt {p : Parts} (h : Sized p) : goFrame (rustPayload p) = true := by
  rw [frameIff]
  exact ⟨payloadWidth h, by rw [layout]; rfl⟩

theorem decodedWidths {w : Wire} (h : goFrame w = true) : Sized (goFields w) := by
  have n := ((frameIff w).mp h).1
  simp only [Sized, goFields, piece, List.length_take, List.length_drop, n]
  decide +kernel

theorem extendPrefix {lo hi : Nat} (h : lo ≤ hi) (w : Wire) :
    w.take lo ++ piece w lo hi = w.take hi := by
  unfold piece
  rw [← List.drop_take]
  have z := List.take_append_drop lo (w.take hi)
  rwa [List.take_take, Nat.min_eq_left h] at z

-- This direction starts from an arbitrary slice, with no writer hypothesis.
theorem reconstruct {w : Wire} (h : goFrame w = true) : rustPayload (goFields w) = w := by
  obtain ⟨n,v⟩ := (frameIff w).mp h
  rw [layout, ← v]
  unfold goFields
  dsimp only
  rw [extendPrefix (by decide), extendPrefix (by decide), extendPrefix (by decide),
      extendPrefix (by omega), List.take_length]

theorem frameImage (w : Wire) :
    goFrame w = true ↔ ∃ p, Sized p ∧ rustPayload p = w := by
  constructor
  · exact fun h => ⟨goFields w, decodedWidths h, reconstruct h⟩
  · rintro ⟨p,h,rfl⟩
    exact frameBuilt h

theorem wireInjective {p q : Parts} (a : Sized p) (b : Sized q)
    (same : rustPayload p = rustPayload q) : p = q :=
  (roundTrip a).symm.trans ((congrArg goFields same).trans (roundTrip b))

#print axioms layouts
#print axioms typedWidths
#print axioms rustCopiesFit
#print axioms layout
#print axioms payloadWidth
#print axioms preparedBytes
#print axioms goEncoder
#print axioms sliceEq
#print axioms roundTrip
#print axioms noteRoundTrip
#print axioms frameIff
#print axioms frameBuilt
#print axioms decodedWidths
#print axioms extendPrefix
#print axioms reconstruct
#print axioms frameImage
#print axioms wireInjective

end Ghost.CommitBody
