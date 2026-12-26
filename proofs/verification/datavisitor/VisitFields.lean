import ExtractedVisitor

namespace Ghost.DataVisitor
open HeaderParse DataRecovery Recovery
open ReceiptRead (Visit Appended HeadBytes)

theorem purposeIff {n p : Nat} : spendCode n = some p ↔ n = p ∧ (p = 1 ∨ p = 2) := by
  unfold spendCode
  split <;> simp_all <;> grind

theorem dataRowFields {h : HeadBytes} (ok : h.ok) {note salt : Bytes}
    (n : note.length = 380) (s : salt.length = 16) :
    dataRow (h.wire ++ note ++ salt) = h.appended note (some salt) := by
  have size := ReceiptRead.headWidth ok
  have extra := ReceiptRead.cut salt size n
  have tail := ReceiptRead.lastCut (a := h.wire ++ note) (i := 420)
    (by simp only [List.length_append,size,n]) s
  rw [dataRow,ReceiptRead.noteBytes,ReceiptRead.saltBytes,extra,tail,List.append_assoc]
  exact ReceiptRead.commonHead ok _ _ _

theorem callbackAppend {o : Inputs} {v : Visit} {r} :
    callback o v = .append r ↔ v.success = true ∧ v.log.topics = [o.commitTag] ∧
      v.log.data.length = 436 ∧ dataRow v.log.data = r := by
  unfold callback paidData
  split <;> simp_all
  split <;> simp_all <;> grind

theorem callbackSpend {o : Inputs} {v : Visit} {m p} :
    callback o v = .spend m p ↔ v.success = true ∧ v.log.topics = [o.spendTag,m] ∧
      v.log.data.length = 21 ∧ code v.log.data = p ∧ (p = 1 ∨ p = 2) := by
  unfold callback paidData
  split <;> simp_all
  split <;> simp_all <;> split <;> simp_all <;> grind [spendCode]

theorem spendBytes {o : Inputs} {v : Visit} {m p} :
    callback o v = .spend m p ↔ v.success = true ∧ v.log.topics = [o.spendTag,m] ∧
      ∃ b : UInt8, ∃ party, v.log.data = b::party ∧ party.length = 20 ∧
        b.toNat = p ∧ (p = 1 ∨ p = 2) := by
  rw [callbackSpend]
  cases v.log.data <;> simp [code] <;> grind

-- On a fixed-width field the numeric names in DataRecovery are a lossless
-- view of the bytes. Equal marker names therefore identify equal topics.
theorem fixedNames {left right : Bytes} (w : left.length = right.length) :
    integer left = integer right ↔ left = right :=
  ⟨integer_injective w, congrArg _⟩

def addressed (o : Inputs) (v : Visit) : Addressed :=
  let topics := match v.log.topics with
    | [t] => if t = o.commitTag then DataRecovery.Topics.commit (entry o (dataRow v.log.data))
      else .other
    | [t,m] => if t = o.spendTag then .reveal (integer m) else .other
    | _ => .other
  ⟨v.success,topics,v.log.data.length,code v.log.data⟩

theorem decodeEquals (o : Inputs) (v : Visit) :
    toEvent o (callback o v) = decodeLog (addressed o v) := by
  simp only [decodeLog,addressed,callback,paidData]
  cases v.success with
  | false => rfl
  | true =>
    split <;> simp [dataLog,commitSize,spendSize,spendCode,revealCode,revokeCode,toEvent] <;> grind

theorem spendEvent {o : Inputs} {v : Visit} {m p} :
    toEvent o (callback o v) = .spend m p ↔ ∃ b, integer b = m ∧ callback o v = .spend b p := by
  cases callback o v <;> simp [toEvent] <;> grind

theorem appendEvent {o : Inputs} {v : Visit} {x} :
    toEvent o (callback o v) = .append x ↔ ∃ r, entry o r = x ∧ callback o v = .append r := by
  cases callback o v <;> simp [toEvent] <;> grind

theorem rowBounds {o : Inputs} {v : Visit} {r : Appended}
    (h : callback o v = .append r) :
    r.tree < 2^32 ∧ r.position < 2^32 ∧ r.leaf.length = 32 ∧ r.note.length = 380 ∧
    ∃ salt, r.salt = some salt ∧ salt.length = 16 := by
  obtain ⟨_,_,width,rfl⟩ := callbackAppend.mp h
  refine ⟨length_fits ?_,length_fits ?_,?_,?_,_,rfl,?_⟩ <;>
    simp [dataRow,ReceiptRead.head,ReceiptRead.part,width,ReceiptRead.noteBytes,ReceiptRead.saltBytes]

#print axioms purposeIff
#print axioms dataRowFields
#print axioms callbackAppend
#print axioms callbackSpend
#print axioms spendBytes
#print axioms fixedNames
#print axioms decodeEquals
#print axioms spendEvent
#print axioms appendEvent
#print axioms rowBounds

end Ghost.DataVisitor
