import EncodingChecks

namespace Ghost.RevealEncoding

-- The two public envelopes have the same field widths through the proof.
structure Header where
  kind : UInt8
  common : Common
  action : Bytes
  party : Bytes
  amount : Bytes

def Header.base (h : Header) :=
  [h.kind] ++ h.common.version ++ h.common.chain ++ h.common.marker ++ h.common.root

def Header.bytes (h : Header) := h.base ++ h.action ++ h.party ++ h.amount ++ h.common.fee

def Coin.header (x : Coin) : Header := ⟨80, x.toCommon, x.remainder, x.recipient, x.out⟩

def Data.action (p : Purpose) : Bytes :=
  List.replicate 31 (0 : UInt8) ++ [match p with | .reveal => (1 : UInt8) | .revoke => 2]

def Data.header (x : Data) : Header :=
  ⟨81, x.toCommon, Data.action x.purpose, x.party.drop 12, List.replicate 32 0⟩

def Common.Widths (x : Common) :=
  x.version.length = 2 ∧ x.chain.length = 8 ∧ x.marker.length = 32 ∧
  x.root.length = 32 ∧ x.fee.length = 32

def Coin.Widths (x : Coin) :=
  x.toCommon.Widths ∧ x.remainder.length = 32 ∧ x.recipient.length = 20 ∧
  x.out.length = 32 ∧ x.note.length = 380 ∧ x.tag.length = 16

def Data.Widths (x : Data) := x.toCommon.Widths ∧ x.party.length = 32 ∧ x.cf.length = 32

def Header.Widths (h : Header) :=
  h.common.Widths ∧ h.action.length = 32 ∧ h.party.length = 20 ∧ h.amount.length = 32

theorem coinHeader (x : Coin) (w : x.Widths) : x.header.Widths := by
  obtain ⟨common,r,p,a,_⟩ := w
  exact ⟨common,r,p,a⟩

theorem dataHeader (x : Data) (w : x.Widths) : x.header.Widths := by
  obtain ⟨common,p,_⟩ := w
  exact ⟨common,by simp [Data.header,Data.action],by simp [Data.header,p],by simp [Data.header]⟩

theorem headerSize (h : Header) (w : h.Widths) :
    h.base.length = 75 ∧ h.bytes.length = 191 := by
  obtain ⟨⟨v,c,m,r,f⟩,t,p,a⟩ := w
  simp [Header.bytes,Header.base,v,c,m,r,f,t,p,a]

def payload (h : Header) (proof : Bytes) :=
  h.bytes ++ proof ++ List.replicate (1638400 - proof.length) 0

def Coin.packet (x : Coin) (proof : Bytes) := payload x.header proof ++ x.note ++ x.tag

def Data.packet (x : Data) (proof : Bytes) :=
  payload x.header proof ++ x.cf ++ List.replicate 124 0

theorem growOnly (b : Bytes) (n : Nat) (h : b.length ≤ n) :
    resize b n 0 = b ++ List.replicate (n - b.length) 0 := by
  rw [resize,List.take_of_length_le h]

theorem padded (h : Header) (proof : Bytes) (w : h.Widths) (n : proof.length ≤ 1638400) :
    resize (h.bytes ++ proof) 1638591 0 = payload h proof := by
  have size := (headerSize h w).2
  have diff : 1638591 - (h.bytes ++ proof).length = 1638400 - proof.length := by
    rw [List.length_append]; omega
  rw [growOnly _ _ (by rw [List.length_append]; omega),diff]
  rfl

theorem payloadSize (h : Header) (proof : Bytes) (w : h.Widths) (n : proof.length ≤ 1638400) :
    (payload h proof).length = 1638591 := by
  simp only [payload,List.length_append,List.length_replicate,(headerSize h w).2]
  omega

theorem coinWrites (x : Coin) (proof : Bytes) (w : x.Widths) (n : proof.length ≤ 1638400) :
    emit [] (x.writes proof) = x.packet proof := by
  change resize (x.header.bytes ++ proof) 1638591 0 ++ x.note ++ x.tag = _
  rw [padded _ _ (coinHeader x w) n]
  rfl

theorem purposeWord (p : Purpose) :
    List.replicate 31 (0 : UInt8) ++ [purposeCode p] = Data.action p := by
  cases p <;> rfl

theorem dataWrites (x : Data) (proof : Bytes) (w : x.Widths) (n : proof.length ≤ 1638400) :
    emit [] (x.writes proof) = x.packet proof := by
  rw [Data.writes,purposeWord]
  change resize (resize (x.header.bytes ++ proof) 1638591 0 ++ x.cf) 1638747 0 = _
  rw [padded _ _ (dataHeader x w) n]
  have len : (payload x.header proof ++ x.cf).length = 1638623 := by
    rw [List.length_append,payloadSize _ _ (dataHeader x w) n,w.2.2]
  rw [growOnly _ _ (by omega),len]
  rfl

theorem coinLength (x : Coin) (proof : Bytes) (w : x.Widths) (n : proof.length ≤ 1638400) :
    (x.packet proof).length = 1638987 := by
  have ⟨_,_,_,_,note,tag⟩ := w
  simp only [Coin.packet,List.length_append,payloadSize _ _ (coinHeader x w) n,note,tag]

theorem dataLength (x : Data) (proof : Bytes) (w : x.Widths) (n : proof.length ≤ 1638400) :
    (x.packet proof).length = 1638747 := by
  simp only [Data.packet,List.length_append,payloadSize _ _ (dataHeader x w) n,w.2.2,List.length_replicate]

#print axioms coinHeader
#print axioms dataHeader
#print axioms headerSize
#print axioms growOnly
#print axioms padded
#print axioms payloadSize
#print axioms coinWrites
#print axioms purposeWord
#print axioms dataWrites
#print axioms coinLength
#print axioms dataLength

end Ghost.RevealEncoding
