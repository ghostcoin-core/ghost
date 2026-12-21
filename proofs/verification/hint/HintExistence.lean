import HintCells

namespace Ghost.Hint

variable {d : Values} {w h a u : Int}

theorem readWritten (f : Fields d) : read (writeCells d) = d := by
  have a : packed (writeCells d) 0 6 = d.high := by
    apply restore f.high.1 f.high.2
    intro i lt
    simp only [writeCells,Nat.zero_add]
    repeat' first | rfl | omega | split
  have b : packed (writeCells d) 6 6 = d.room := by
    apply restore f.room.1 f.room.2
    intro i lt
    simp only [writeCells,Nat.add_sub_cancel_left]
    repeat' first | rfl | omega | split
  have c : packed (writeCells d) 14 18 = d.shifted := by
    apply restore f.shifted.1 f.shifted.2
    intro i lt
    simp only [writeCells,Nat.add_sub_cancel_left]
    repeat' first | rfl | omega | split
  have e : packed (writeCells d) 32 18 = d.slack := by
    apply restore f.slack.1 f.slack.2
    intro i lt
    simp only [writeCells,Nat.add_sub_cancel_left]
    repeat' first | rfl | omega | split
  have g : packed (writeCells d) 51 17 = d.distance := by
    apply restore f.distance.1 f.distance.2
    intro i lt
    simp only [writeCells,Nat.add_sub_cancel_left]
    repeat' first | rfl | omega | split
  have i : packed (writeCells d) 70 6 = d.result := by
    apply restore f.result.1 f.result.2
    intro i lt
    simp only [writeCells,Nat.add_sub_cancel_left]
    repeat' first | rfl | omega | split
  have j : packed (writeCells d) 76 6 = d.remaining := by
    apply restore f.remaining.1 f.remaining.2
    intro i lt
    simp only [writeCells,Nat.add_sub_cancel_left]
    repeat' first | rfl | omega | split
  unfold read
  rw [a,b,c,e,g,i,j]
  rfl

theorem validEncoding (f : Fields d) (inv : inField d.inv) (e : Enabled d) :
    Valid (writeCells d) := by
  exact ⟨fun i _ => writtenField f inv i,writtenAssertions f,
    by rw [readWritten f]; exact e⟩

def encode (w h : Int) :=
  writeCells (assign ((w + 95231) / 190464) ((w + 95231) % 190464) h)

theorem honest (lo : 0 ≤ w) (hi : w ≤ q - 1 + half) (bit : isBit h) :
    Valid (encode w h) ∧ incoming (read (encode w h)) % (modulus : Int) = w ∧
    encode w h 68 = h := by
  unfold q half at hi
  have alo : 0 ≤ (w + 95231) / 190464 := by omega
  have ahi : (w + 95231) / 190464 ≤ 44 := by omega
  have ulo : 0 ≤ (w + 95231) % 190464 := by omega
  have uhi : (w + 95231) % 190464 ≤ 190463 := by omega
  have f := assignment alo ahi ulo uhi bit
  refine ⟨validEncoding f (inverseCell alo ahi).1 (enabledAssignment alo ahi _ bit),?_,rfl⟩
  unfold encode
  rw [readWritten f]
  dsimp [assign,incoming]
  unfold modulus
  omega

theorem everyCoefficient (lo : 0 ≤ w) (hi : w ≤ q - 1 + half) (bit : isBit h) :
    ∃ r, Valid r ∧ incoming (read r) % (modulus : Int) = w ∧ r 68 = h ∧
      packed r 70 6 = useHint h w := by
  have built := honest lo hi bit
  refine ⟨encode w h,built.1,built.2.1,built.2.2,?_⟩
  rw [matchesNative built.1 lo hi built.2.1,built.2.2]

end Ghost.Hint

#print axioms Ghost.Hint.readWritten
#print axioms Ghost.Hint.validEncoding
#print axioms Ghost.Hint.honest
#print axioms Ghost.Hint.everyCoefficient
