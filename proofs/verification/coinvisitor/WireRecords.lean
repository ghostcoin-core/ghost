import ExtractedWire

namespace Ghost.CoinVisitor
open HeaderParse CoinRecovery
open ReceiptRead (Appended)

theorem asNumber (xs : Bytes) : integer xs = CoinAdmission.value xs := rfl

theorem fixedWord {xs : Bytes} {n : Nat} (width : xs.length = n) :
    CoinAdmission.pack n (integer xs) = xs := by
  apply integer_injective ((CoinAdmission.packedSize ..).trans width.symm)
  rw [asNumber,CoinAdmission.readPacked]
  exact integer_width (Nat.le_of_eq width)

theorem commitFields (o : Inputs) (a : Appended) (v : Bytes) :
    lower o (.commit a v) =
      ⟨a.tree,a.position,integer a.leaf,.commit (integer (a.salt.getD [])) (integer v),attempts o a⟩ ∧
      mark (.commit a v) = none := ⟨rfl,rfl⟩

theorem revealFields (o : Inputs) (a : Appended) (m party payout : Bytes) :
    lower o (.reveal a m party payout) =
      ⟨a.tree,a.position,integer a.leaf,.reveal (integer m),attempts o a⟩ ∧
      mark (.reveal a m party payout) = some m := ⟨rfl,rfl⟩

theorem legacyIff {o a n} :
    readNote (attempts o a) = .opened n ↔ o.current a = .opened n ∨
      (o.current a = .unrelated ∧ (∀ b ∈ a.note.drop 156, b = 0) ∧
        o.legacy a (a.note.take 156) = .opened n) := by
  simp [fallback,attempts]

theorem shortNote {o a n} {note : Bytes} (size : note.length = 156)
    (old : a.note = note ++ List.replicate 224 0) (ignored : o.current a = .unrelated) :
    readNote (attempts o a) = .opened n ↔ o.legacy a note = .opened n := by
  simp [legacyIff,ignored,old,← size]

theorem globalIndex (o : Inputs) (r : ReceiptRead.Record) :
    global (lower o r) = insertAt (appended r) ∧
      (admitted (appended r) = true ↔ global (lower o r) < noPosition) := by
  exact ⟨rfl,decide_eq_true_iff⟩

theorem fitsWord {a : Appended} (tree : a.tree < capacity) (position : a.position < capacity) :
    a.tree * capacity < 2^64 ∧ insertAt a < 2^64 := by
  unfold insertAt
  unfold capacity at *
  omega

theorem markerEntry (o : Inputs) (r : ReceiptRead.Record) :
    addition (lower o r) = (mark r).toList.map (fun m => (integer m,insertAt (appended r))) := by
  cases r <;> rfl

theorem packetOrder {o b rs} (decoded : recoveredRows o b = some rs) :
    (packet o b).receipts = true ∧ (packet o b).records = rs.map (lower o) := by
  simp [packet,transfer,decoded]

theorem rootAndOrder {o b rs} :
    recoveredRows o b = some rs ↔ o.root b.raw = b.receiptRoot ∧
      ReceiptRead.FromBlock o.account o.tags b.raw rs := by
  simp only [recoveredRows,ReceiptRead.blockIff,List.map_id]

#print axioms asNumber
#print axioms fixedWord
#print axioms commitFields
#print axioms revealFields
#print axioms legacyIff
#print axioms shortNote
#print axioms globalIndex
#print axioms fitsWord
#print axioms markerEntry
#print axioms packetOrder
#print axioms rootAndOrder

end Ghost.CoinVisitor
