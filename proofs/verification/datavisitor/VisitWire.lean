import VisitTrace

namespace Ghost.DataVisitor
open HeaderParse DataRecovery Recovery
open ReceiptRead (Visit Prefix WellFormed)

-- This description uses canonical RLP fields and the original log index,
-- independently of either the callback or the recovered record.
def Origin (o : Inputs) (raw : Bytes) (v : Visit) :=
  ∃ h rows, WellFormed raw h ∧ Prefix h.logs rows [] ∧
    rows[v.index]? = some v.log ∧ v.log.address = o.account ∧ v.success = h.success

theorem originated {o raw v} (ok : Event.bad ∉ packet o raw) :
    v ∈ (trace o raw).calls ↔ Origin o raw v := by
  constructor
  · intro member
    obtain ⟨h,rows,head,logs,eq⟩ := parseIff.mp ⟨(cleanPacket ok).1,rfl⟩
    rw [eq] at member
    obtain ⟨i,l,hit,addr,rfl⟩ := ReceiptRead.eventIndex.mp member
    exact ⟨h,rows,head,logs,by simpa using hit,addr,rfl⟩
  · rintro ⟨h,rows,head,logs,seen,addr,success⟩
    have e := (@parseIff o raw (ReceiptRead.events o.account h.success 0 rows)).mpr
      ⟨h,rows,head,logs,rfl⟩
    rw [e.2]
    exact ReceiptRead.eventIndex.mpr ⟨v.index,v.log,seen,addr,by simp [← success]⟩

theorem logSizes {raw rows tail} (h : Prefix raw rows tail) {l} (seen : l ∈ rows) :
    l.address.length = 20 ∧ (∀ t ∈ l.topics, t.length = 32) ∧ l.data.length < 2^32 := by
  induction h with
  | empty => contradiction
  | cons step _ ih =>
    rcases List.mem_cons.mp seen with rfl | rest
    · obtain ⟨content,_,shape⟩ := step
      exact ReceiptRead.logWidths (ReceiptRead.logIff.mpr shape)
    exact ih rest

theorem topicBound {o raw v} (h : Origin o raw v) : ∀ t ∈ v.log.topics, t.length = 32 := by
  obtain ⟨_,_,_,before,hit,_⟩ := h
  exact (logSizes before (List.mem_of_getElem? hit)).2.1

theorem eventOrigin {o raw e} (good : Event.bad ∉ packet o raw) :
    e ∈ packet o raw ↔ ∃ v, Origin o raw v ∧ toEvent o (callback o v) = e := by
  simp only [packet,terminal,(cleanPacket good).1,if_true,List.append_nil,emitted,List.mem_map,
    originated good]

def Spending (o : Inputs) (wire : Bytes) (m p : Nat) :=
  ∃ v marker, Origin o wire v ∧ v.success = true ∧ v.log.topics = [o.spendTag,marker] ∧
    integer marker = m ∧ ∃ b : UInt8, ∃ party, v.log.data = b::party ∧ party.length = 20 ∧
      b.toNat = p ∧ (p = 1 ∨ p = 2)

theorem spendOrigin {o raw m p} (good : Event.bad ∉ packet o raw) :
    Event.spend m p ∈ packet o raw ↔ Spending o raw m p := by
  rw [eventOrigin good]
  constructor
  · rintro ⟨v,seen,eq⟩
    obtain ⟨marker,number,callbackOK⟩ := spendEvent.mp eq
    obtain ⟨paid,topics,condition⟩ := spendBytes.mp callbackOK
    exact ⟨v,marker,seen,paid,topics,number,condition⟩
  · rintro ⟨v,marker,seen,paid,topics,number,condition⟩
    exact ⟨v,seen,spendEvent.mpr ⟨marker,number,spendBytes.mpr ⟨paid,topics,condition⟩⟩⟩

theorem spendWidth {o raw m p} (h : Spending o raw m p) :
    m < 2^256 ∧ (p = 1 ∨ p = 2) := by
  obtain ⟨v,marker,seen,_,tags,rfl,_,_,_,_,_,why⟩ := h
  have width : marker.length = 32 := topicBound seen marker (by simp [tags])
  exact ⟨integer_width (Nat.le_of_eq width),why⟩

-- The particular topic byte string is determined without any assumption
-- about tag generation, content hashes or decryption.
theorem markerUnique {o o' raw raw' v v' x y}
    (a : Origin o raw v) (b : Origin o' raw' v')
    (one : v.log.topics = [o.spendTag,x]) (two : v'.log.topics = [o'.spendTag,y])
    (same : integer x = integer y) : x = y :=
  integer_injective ((topicBound a x (by simp [one])).trans (topicBound b y (by simp [two])).symm) same

def Commitment (o : Inputs) (raw : Bytes) (x : Entry) :=
  ∃ v, Origin o raw v ∧ v.success = true ∧ v.log.topics = [o.commitTag] ∧
    v.log.data.length = 436 ∧ entry o (dataRow v.log.data) = x

theorem commitOrigin {o raw x} (good : Event.bad ∉ packet o raw) :
    Event.append x ∈ packet o raw ↔ Commitment o raw x := by
  rw [eventOrigin good]
  constructor
  · rintro ⟨v,seen,eq⟩
    obtain ⟨r,item,cb⟩ := appendEvent.mp eq
    obtain ⟨paid,topics,size,rfl⟩ := callbackAppend.mp cb
    exact ⟨v,seen,paid,topics,size,item⟩
  · rintro ⟨v,seen,paid,topics,size,item⟩
    exact ⟨v,seen,appendEvent.mpr ⟨_,item,callbackAppend.mpr ⟨paid,topics,size,rfl⟩⟩⟩

#print axioms originated
#print axioms logSizes
#print axioms topicBound
#print axioms eventOrigin
#print axioms spendOrigin
#print axioms spendWidth
#print axioms markerUnique
#print axioms commitOrigin

end Ghost.DataVisitor
