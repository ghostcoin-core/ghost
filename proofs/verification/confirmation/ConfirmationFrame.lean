import RevealAgreement

namespace Ghost.Confirmation

abbrev Bytes := List UInt8

def segment (packet : Bytes) (start size : Nat) := (packet.drop start).take size

theorem segmentExact {start size : Nat} (before middle after : Bytes)
    (offset : before.length = start) (width : middle.length = size) :
    segment (before ++ middle ++ after) start size = middle := by
  subst start size
  simp [segment,List.append_assoc]

structure Wire where
  kind : UInt8
  version : Bytes
  chain : Bytes
  marker : Bytes
  root : Bytes
  word : Bytes
  party : Bytes
  amount : Bytes
  feeAndProof : Bytes
  slot : Bytes
  lookup : Bytes

def Wire.head (w : Wire) := [w.kind] ++ w.version ++ w.chain
def Wire.base (w : Wire) := w.head ++ w.marker ++ w.root
def Wire.output (w : Wire) := w.base ++ w.word ++ w.party ++ w.amount
def Wire.bytes (w : Wire) := w.output ++ w.feeAndProof ++ w.slot ++ w.lookup

def Widths (w : Wire) :=
  w.version.length = 2 ∧ w.chain.length = 8 ∧ w.marker.length = 32 ∧ w.root.length = 32 ∧
  w.word.length = 32 ∧ w.party.length = 20 ∧ w.amount.length = 32 ∧ w.feeAndProof.length = 1638432

theorem wireWidths (w : Wire) (valid : Widths w) :
    w.head.length = 11 ∧ w.base.length = 75 ∧ w.output.length = 159 ∧
    w.bytes.length = 1638591 + w.slot.length + w.lookup.length := by
  obtain ⟨v,c,m,r,x,p,a,f⟩ := valid
  simp [Wire.bytes,Wire.output,Wire.base,Wire.head,v,c,m,r,x,p,a,f]
  omega

theorem revealFields (w : Wire) (valid : Widths w) :
    segment w.bytes 1 2 = w.version ∧ segment w.bytes 3 8 = w.chain ∧
    segment w.bytes 11 32 = w.marker ∧ segment w.bytes 75 32 = w.word ∧
    segment w.bytes 107 20 = w.party ∧ segment w.bytes 127 32 = w.amount := by
  obtain ⟨head,base,_,_⟩ := wireWidths w valid
  obtain ⟨v,c,m,_,x,p,a,_⟩ := valid
  let rest := w.feeAndProof ++ w.slot ++ w.lookup
  let output := w.word ++ w.party ++ w.amount ++ rest
  let tail := w.marker ++ w.root ++ output
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have cut := segmentExact (start := 1) [w.kind] w.version (w.chain ++ tail) rfl v
    simpa only [Wire.bytes,Wire.output,Wire.base,Wire.head,tail,output,rest,List.append_assoc] using cut
  · have cut := segmentExact (start := 3) ([w.kind] ++ w.version) w.chain tail (by simp [v]) c
    simpa only [Wire.bytes,Wire.output,Wire.base,Wire.head,tail,output,rest,List.append_assoc] using cut
  · have cut := segmentExact w.head w.marker (w.root ++ output) head m
    simpa only [Wire.bytes,Wire.output,Wire.base,output,rest,List.append_assoc] using cut
  · have cut := segmentExact w.base w.word (w.party ++ w.amount ++ rest) base x
    simpa only [Wire.bytes,Wire.output,rest,List.append_assoc] using cut
  · have cut := segmentExact (start := 107) (w.base ++ w.word) w.party (w.amount ++ rest)
      (by simp [base,x]) p
    simpa only [Wire.bytes,Wire.output,rest,List.append_assoc] using cut
  · have cut := segmentExact (start := 127) (w.base ++ w.word ++ w.party) w.amount rest
      (by simp [base,x,p]) a
    simpa only [Wire.bytes,Wire.output,rest,List.append_assoc] using cut

theorem coinNote (w : Wire) (valid : Widths w) (note : w.slot.length = 380)
    (tag : w.lookup.length = 16) :
    w.bytes.length = coinSize ∧ segment w.bytes 1638591 380 = w.slot := by
  obtain ⟨_,_,output,total⟩ := wireWidths w valid
  have proofBytes := valid.2.2.2.2.2.2.2
  refine ⟨by rw [total,note,tag],?_⟩
  exact segmentExact (w.output ++ w.feeAndProof) w.slot w.lookup (by simp [output,proofBytes]) note

theorem decisionBytes (w : Wire) (valid : Widths w) (slot : w.slot.length = 156)
    (tag : w.lookup = []) (first : Bytes) (purpose : UInt8)
    (word : w.word = first ++ [purpose]) :
    w.bytes.length = dataSize ∧ first.length = 31 ∧
    segment w.bytes 75 31 = first ∧ segment w.bytes 106 21 = purpose :: w.party := by
  obtain ⟨_,base,_,total⟩ := wireWidths w valid
  obtain ⟨_,_,_,_,wordSize,party,_,_⟩ := valid
  have early : first.length = 31 := by rw [word,List.length_append] at wordSize; simp at wordSize; omega
  let tail := w.amount ++ w.feeAndProof ++ w.slot ++ w.lookup
  refine ⟨by rw [total,slot,tag]; rfl,early,?_,?_⟩
  · have cut := segmentExact w.base first ([purpose] ++ w.party ++ tail) base early
    simpa only [Wire.bytes,Wire.output,word,tail,List.append_assoc] using cut
  · have cut := segmentExact (start := 106) (size := 21) (w.base ++ first) ([purpose] ++ w.party)
      tail (by simp [base,early]) (by simp [party])
    simpa only [Wire.bytes,Wire.output,word,tail,List.append_assoc,List.singleton_append] using cut

theorem commitBytes (version fingerprint salt note tag : Bytes)
    (v : version.length = 2) (f : fingerprint.length = 32) (s : salt.length = 16)
    (n : note.length = 380) (t : tag.length = 16) :
    let payload := version ++ fingerprint ++ salt ++ note ++ tag
    payload.length = 446 ∧ segment payload 2 32 = fingerprint ∧
      segment payload 34 16 = salt ∧ segment payload 50 380 = note := by
  refine ⟨by simp [v,f,s,n,t],?_,?_,?_⟩
  · simpa only [List.append_assoc] using segmentExact version fingerprint (salt ++ note ++ tag) v f
  · have cut := segmentExact (start := 34) (version ++ fingerprint) salt (note ++ tag)
      (by simp [v,f]) s
    simpa only [List.append_assoc] using cut
  · exact segmentExact (version ++ fingerprint ++ salt) note tag (by simp [v,f,s]) n

end Ghost.Confirmation

#print axioms Ghost.Confirmation.segmentExact
#print axioms Ghost.Confirmation.wireWidths
#print axioms Ghost.Confirmation.revealFields
#print axioms Ghost.Confirmation.coinNote
#print axioms Ghost.Confirmation.decisionBytes
#print axioms Ghost.Confirmation.commitBytes
