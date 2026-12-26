import GoCoreProofs
import TotalWire

namespace Ghost.TotalWords

open Ghost.CodeProofs

def asNats (bs : List Byte) : List Nat := bs.map Fin.val

theorem natProjection (x : StorageWord) : asNats (wire x) = bytes x := by
  rfl

theorem rustWord (x : StorageWord) :
    Rust.amount_is_valid (asNats (wire x)) = true ↔ bigValue x < 2^96 := by
  rw [natProjection, ← highExact]
  rfl

theorem extractedRust (bs : List Byte) :
    (parse bs).isSome = true ↔ bs.length = 32 ∧ Rust.amount_is_valid (asNats bs) = true := by
  by_cases h : bs.length = 32
  · have same : Rust.amount_is_valid (asNats bs) = true ↔ bigValue (group bs) < 2^96 := by
      have temp := rustWord (group bs)
      rw [wireGroup bs h] at temp
      exact temp
    simp only [same, h, and_iff_right, parse, ↓reduceIte, readAmount, highExact]
    split <;> simp_all
  · simp [wrongLength _ h, h]

theorem extractedGo (bs : List Byte) :
    Go.go_readAmount_ok (asNats bs) = true ↔ (parse bs).isSome = true := by
  rw [Go.readAmount_rust_go_equiv, extractedRust]
  simp [asNats]

theorem goAccepted (bs : List Byte) :
    Go.go_readAmount_ok (asNats bs) = true ↔
      ∃ v, value v < 2^96 ∧ bs = wire (bytes32 v) := by
  rw [extractedGo, Option.isSome_iff_exists]
  simp only [acceptedWire]

theorem goZero (bs : List Byte) :
    parse bs = some (words 0) ↔ bs = List.replicate 32 0 := by
  rw [acceptedWire]
  have z : value (words 0) < 2^96 := by decide
  rw [and_iff_right z]
  rfl

theorem rustGoDecoded (bs : List Byte) :
    (Go.go_readAmount_ok (asNats bs) = true ∧ Rust.amount_is_valid (asNats bs) = true) ↔
    ∃ v, parse bs = some v ∧ ∀ y, parse bs = some y → y = v := by
  rw [extractedGo]
  constructor
  · rintro ⟨h,_⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v,hv,fun _ h' => Option.some.inj (h'.symm.trans hv)⟩
  · rintro ⟨x,h,_⟩
    have ok : (parse bs).isSome = true := by simp [h]
    exact ⟨ok,((extractedRust bs).mp ok).2⟩

#print axioms natProjection
#print axioms rustWord
#print axioms extractedRust
#print axioms extractedGo
#print axioms goAccepted
#print axioms goZero
#print axioms rustGoDecoded

end Ghost.TotalWords
