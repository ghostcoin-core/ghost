import TrieWalk

namespace Ghost.Opening

/-- A typed ordinary success at any valid cumulative gas, including a
    nonzero position. Bloom and event signature are inputs. -/
structure Issued where
  item : Use
  location : Location
  earlierGas : Nat
  bloom : Bloom
  topic : Digest

def Issued.bytes (e : Issued) := receiptEncoding (logBody e.item e.location)
    (e.item.packet.byte 0) (e.earlierGas + e.item.gas) e.bloom e.topic

def Issued.outcome (e : Issued) := Request.notice e.location (.spend e.item)

def Issued.valid (K : Hash) (e : Issued) :=
  Verified K e.item ∧ sizedLog e.item e.location ∧
  e.earlierGas + e.item.gas ≤ blockCeiling

theorem receiptSize (e : Issued) :
    e.bytes.length = if e.item.kind = .coinV2 then 839 else 384 := by
  simp only [Issued.bytes,receiptEncoding,byteString,rlpList,logEncoding,
    List.length_append,List.length_cons,List.length_nil,rawBytes,fixed,List.length_ofFn,payloadWidth]
  cases e.item.kind <;> decide +kernel

theorem encodedNotice {K e f} (a : Issued.valid K e) (b : Issued.valid K f)
    (eq : e.bytes = f.bytes) :
    e.item.kind = f.item.kind ∧
    e.earlierGas + e.item.gas = f.earlierGas + f.item.gas ∧ e.outcome = f.outcome := by
  have width := congrArg List.length eq
  rw [receiptSize,receiptSize] at width
  have k : e.item.kind = f.item.kind := by
    cases he : e.item.kind <;> cases hf : f.item.kind <;>
      simp only [he,hf] at width <;> first | rfl | contradiction
  have size : (logBody e.item e.location).payload.length =
      (logBody f.item f.location).payload.length := by
    rw [payloadWidth,payloadWidth,k]
  have out := logDeterminesNotice a.2.1 b.2.1 (sameBytesLog size eq)
  refine ⟨k,?_,out⟩
  have logs : (logEncoding (logBody e.item e.location) e.topic).length =
      (logEncoding (logBody f.item f.location) f.topic).length := by
    simp only [logEncoding,byteString,rlpList,List.length_append,rawBytes,fixed,List.length_ofFn,size]
  unfold Issued.bytes receiptEncoding at eq
  have h := List.append_inj eq (by rfl)
  have fields := listPayload (by
    simp only [List.length_append,rlpList,byteString,fixed,rawBytes,List.length_ofFn,logs]) h.2
  have firstTwo := (List.append_inj fields (by
    simp only [List.length_append,byteString,fixed,rawBytes,List.length_ofFn])).1
  have first := (List.append_inj firstTwo (by
    simp only [List.length_append,byteString,fixed,List.length_ofFn])).1
  have gas := stringPayload (by simp only [fixed,List.length_ofFn]) (List.append_cancel_left first)
  exact fixedSame (fitsGas a.1 a.2.2).2 (fitsGas b.1 b.2.2).2 gas

theorem receiptAt {K H read root i xs ys e f}
    (a : Issued.valid K e) (b : Issued.valid K f) (bound : pairwiseBound H xs ys)
    (left : authentic H read root i xs (some e.bytes))
    (right : authentic H read root i ys (some f.bytes)) :
    e.outcome = f.outcome :=
  (encodedNotice a b (Option.some.inj (uniqueIndex bound left right))).2.2

structure Selected where
  txRoot : Digest
  receiptRoot : Digest
  index : TxIndex

def txWidth (k : Kind) := if k = .coinV2 then coinLength else dataLength

def ordinaryBytes (u : Use) := fieldBytes u.packet 0 (txWidth u.kind)

structure Pair where
  txPath : TrieProof
  issued : Issued
  receiptPath : TrieProof

def Pair.tx (p : Pair) := ordinaryBytes p.issued.item

def Included (K H : Hash) (read : Decode) (s : Selected) (p : Pair) :=
  p.issued.valid K ∧ authentic H read s.txRoot s.index p.txPath (some p.tx) ∧
  authentic H read s.receiptRoot s.index p.receiptPath (some p.issued.bytes)

theorem samePair {K H read s x y}
    (a : Included K H read s x) (b : Included K H read s y)
    (tx : pairwiseBound H x.txPath y.txPath)
    (receipts : pairwiseBound H x.receiptPath y.receiptPath) :
    x.tx = y.tx ∧ x.issued.outcome = y.issued.outcome :=
  ⟨Option.some.inj (uniqueIndex tx a.2.1 b.2.1),
    receiptAt a.1 b.1 receipts a.2.2 b.2.2⟩

theorem pairBound {K H read s x} (progress : advances read)
    (a : Included K H read s x) : x.txPath.length + x.receiptPath.length ≤ 40 :=
  Nat.add_le_add (proofBound progress a.2.1) (proofBound progress a.2.2)

theorem txBytesAgree {x y : Use} (k : x.kind = y.kind)
    (eq : ordinaryBytes x = ordinaryBytes y) :
    ∀ i, i < txWidth x.kind → x.packet.byte i = y.packet.byte i := by
  unfold ordinaryBytes at eq
  rw [← k] at eq
  intro i hi
  have same := congrFun (vectorInjective eq) ⟨i,hi⟩
  simpa only [Nat.zero_add] using same

theorem envelopeField {x y : Use} (k : x.kind = y.kind)
    (eq : ordinaryBytes x = ordinaryBytes y) (offset width : Nat)
    (limit : offset + width ≤ nodeProof) :
    x.packet.field offset width = y.packet.field offset width := by
  have within : nodeProof ≤ txWidth x.kind := by
    unfold txWidth
    split <;> decide
  apply readEqual
  intro i hi
  exact txBytesAgree k eq (offset+i) (by omega)

theorem sameCharge {K H read s x y}
    (a : Included K H read s x) (b : Included K H read s y)
    (tx : pairwiseBound H x.txPath y.txPath)
    (receipts : pairwiseBound H x.receiptPath y.receiptPath) :
    let u := x.issued.item
    let v := y.issued.item
    u.input.slot K = v.input.slot K ∧ u.packet.out = v.packet.out ∧
    u.packet.fee = v.packet.fee ∧ u.packet.recipient = v.packet.recipient := by
  have eq := (samePair a b tx receipts).1
  have k := (encodedNotice a.1 b.1
    (Option.some.inj (uniqueIndex receipts a.2.2 b.2.2))).1
  have field := envelopeField k eq
  have mark : x.issued.item.packet.marker = y.issued.item.packet.marker :=
    congrArg (BitVec.ofNat 256) (field nodeMarker 32 (by decide))
  refine ⟨?_,field nodeOut 32 (by decide),field nodeFee 32 (by decide),
    field nodeRecipient 20 (by decide)⟩
  rw [← charged a.1.1, ← charged b.1.1]
  have coin (u : Use) : u.win.slot = (address u.kind,u.packet.marker) := by
    obtain ⟨c,_,_⟩ := u
    cases c <;> rfl
  rw [coin,coin,k,mark]

end Ghost.Opening
#print axioms Ghost.Opening.receiptSize
#print axioms Ghost.Opening.encodedNotice
#print axioms Ghost.Opening.receiptAt
#print axioms Ghost.Opening.samePair
#print axioms Ghost.Opening.pairBound
#print axioms Ghost.Opening.txBytesAgree
#print axioms Ghost.Opening.envelopeField
#print axioms Ghost.Opening.sameCharge
