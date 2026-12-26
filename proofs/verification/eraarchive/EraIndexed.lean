import EraDecoded
import CodecRange

namespace Ghost.EraArchive
open Ghost.ReceiptImport

/-- A stable page, the expected decoded values at each height, and the
    observed digest decision. The end probe has no corresponding row. -/
structure Indexed where
  page : EraCodec.Page
  bytes : Int
  digest : Bool
  consume : EraCodec.Streams EraCodec.Decoder → EraCodec.Streams EraCodec.Decoder
  block : Nat → Block
  receipts : Nat → Group
  total : Nat → Nat

def source (x : Indexed) : Source :=
  ⟨x.page.start, x.page.count, x.digest,
    List.replicate (x.page.count+1) ⟨x.page, x.consume⟩⟩

variable {H B E : Type} (d : EraCodec.Decoding H B Block Group E) (v : Inspect)

def expected (x : Indexed) (i : Nat) : Row :=
  toRow v i (x.block i) (x.receipts i) (x.total i)

def indexedFile (x : Indexed) : Input :=
  ⟨x.digest, true, x.page.count, (List.range' x.page.start x.page.count).map (expected v x)⟩

def readable (x : Indexed) : Prop :=
  x.page.start < EraCodec.modulus ∧
  EraCodec.admitted x.bytes x.page.start x.page.count = true ∧
  ∀ i, i < x.page.count → EraCodec.yieldsRow x.page (x.page.start+i)
    (EraCodec.makeRow d (toRow v)) (expected v x)

theorem decodedIndex (x : Indexed) (ok : readable d v x) :
    decodeFile d v true (source x) = some (indexedFile v x) := by
  have h := EraCodec.exactRows x.page true (EraCodec.makeRow d (toRow v))
    (expected v x) x.consume x.bytes ok.1 ok.2.1 ok.2.2
  simp only [source, decodeFile, steps, if_true, h, indexedFile]
  rfl

theorem indexList (x : Indexed) :
    (indexedFile v x).rows.map Row.index = List.range' x.page.start x.page.count := by
  simp [indexedFile, List.map_map, Function.comp_def, expected, toRow]

theorem indexedLength (x : Indexed) :
    (indexedFile v x).rows.length = x.page.count := by
  simp [indexedFile]

theorem indexedHeights (x : Indexed) (ok : readable d v x) (i : Nat) :
    i ∈ (indexedFile v x).rows.map Row.index ↔
    x.page.start ≤ i ∧ i < x.page.start + x.page.count ∧ i < EraCodec.modulus := by
  obtain ⟨_,_,_,bound⟩ := (EraCodec.exactMetadata _ _ _ ok.1).mp ok.2.1
  rw [indexList, List.mem_range'_1]
  omega

theorem lastIndex (x : Indexed) (ok : readable d v x)
    (last : x.page.start + x.page.count = EraCodec.modulus) :
    EraCodec.modulus - 1 ∈ (indexedFile v x).rows.map Row.index := by
  rw [indexedHeights d v x ok]
  have := ok.1
  omega

theorem allIndexed (xs : List Indexed) (ok : ∀ x ∈ xs, readable d v x) :
    decodeFiles d v true (xs.map source) = some (xs.map (indexedFile v)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, decodeFiles, decodedIndex d v x (ok x List.mem_cons_self),
      ih (fun a h => ok a (List.mem_cons_of_mem _ h))]
    rfl

theorem indexedReplay (xs : List Indexed) (ops : List Attempt)
    (ready : ∀ x ∈ xs, readable d v x) (c : Cursor)
    (ok : sequence 0 c (xs.map (indexedFile v)))
    (writes : Success (xs.map (indexedFile v)) ops) :
    archive (logs ops) = initialSeed ops ++ payload (groups (xs.map (indexedFile v))).flatten ∧
    syncs (logs ops) = (files (groups (xs.map (indexedFile v)))).length ∧
    storageBytes true (xs.map source) = 426090 * xs.length ∧
    storageBytes false (xs.map source) = 426090 * (xs.map (fun x => x.page.count)).sum := by
  have h := (decodedReplay d v _ _ ops (allIndexed d v xs ready) c ok writes).2
  simpa only [List.length_map, List.map_map, Function.comp_def, indexedLength] using h

theorem indexedAt (x : Indexed) (j : Nat) (hj : j < x.page.count) :
    (indexedFile v x).rows[j]'(by rw [indexedLength]; exact hj) = expected v x (x.page.start+j) := by
  simp [indexedFile, List.getElem_range']

theorem finalRow (x : Indexed) (ok : readable d v x) :
    ∃ n, n < x.page.count ∧
      (indexedFile v x).rows[n]? = some (expected v x (x.page.start+x.page.count-1)) := by
  have pos := ((EraCodec.exactMetadata _ _ _ ok.1).mp ok.2.1).1
  have lt : x.page.count-1 < x.page.count := by omega
  refine ⟨x.page.count-1, lt, ?_⟩
  rw [List.getElem?_eq_getElem (by rw [indexedLength]; exact lt), indexedAt v x _ lt]
  congr 2
  omega

#print axioms decodedIndex
#print axioms indexList
#print axioms indexedLength
#print axioms indexedHeights
#print axioms lastIndex
#print axioms allIndexed
#print axioms indexedReplay
#print axioms indexedAt
#print axioms finalRow

end Ghost.EraArchive
