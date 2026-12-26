import EncodingLayout

namespace Ghost.RevealEncoding

def splitBytes : List Nat → Bytes → List Bytes
  | [], _ => []
  | n :: ns, bytes => bytes.take n :: splitBytes ns (bytes.drop n)

theorem splitExact (fields : List Bytes) :
    splitBytes (fields.map List.length) fields.flatten = fields := by
  induction fields with
  | nil => rfl
  | cons b rest ih => simp [splitBytes,ih]

def widths (n : Nat) := [1,2,8,32,32,32,20,32,32,n,1638400-n]

-- Extract every segment, including the unused part of the proof slot.
theorem coinSlices (x : Coin) (p : Bytes) (w : x.Widths) :
    splitBytes (widths p.length ++ [380,16]) (x.packet p) =
    [[80],x.version,x.chain,x.marker,x.root,x.remainder,x.recipient,x.out,x.fee,
     p,List.replicate (1638400-p.length) 0,x.note,x.tag] := by
  obtain ⟨⟨v,c,m,r,f⟩,t,b,a,n,l⟩ := w
  have read := splitExact [[80],x.version,x.chain,x.marker,x.root,x.remainder,x.recipient,x.out,x.fee,
     p,List.replicate (1638400-p.length) 0,x.note,x.tag]
  simpa only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.length_cons,List.length_nil,List.length_replicate,v,c,m,r,t,b,a,f,n,l,
    Coin.packet,payload,Coin.header,Header.bytes,Header.base,List.append_assoc] using read

theorem dataSlices (x : Data) (p : Bytes) (w : x.Widths) :
    splitBytes (widths p.length ++ [32,124]) (x.packet p) =
    [[81],x.version,x.chain,x.marker,x.root,Data.action x.purpose,x.party.drop 12,
     List.replicate 32 0,x.fee,p,List.replicate (1638400-p.length) 0,x.cf,List.replicate 124 0] := by
  have party : (x.party.drop 12).length = 20 := by simp [w.2.1]
  have code := (dataHeader x w).2.1
  change (Data.action x.purpose).length = 32 at code
  obtain ⟨⟨v,c,m,r,f⟩,_,cf⟩ := w
  have read := splitExact [[81],x.version,x.chain,x.marker,x.root,Data.action x.purpose,x.party.drop 12,
     List.replicate 32 0,x.fee,p,List.replicate (1638400-p.length) 0,x.cf,List.replicate 124 0]
  simpa only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.length_cons,List.length_nil,List.length_replicate,v,c,m,r,code,party,f,cf,
    Data.packet,payload,Data.header,Header.bytes,Header.base,List.append_assoc] using read

theorem proofOffsets (h : Header) (p tail : Bytes) (w : h.Widths) (n : p.length ≤ 1638400) :
    ((payload h p ++ tail).drop 191).take p.length = p ∧
    ((payload h p ++ tail).drop (191 + p.length)).take (1638400-p.length) =
      List.replicate (1638400-p.length) 0 ∧
    (payload h p ++ tail).drop 1638591 = tail := by
  have head := (headerSize h w).2
  have middle : (h.bytes ++ p).length = 191 + p.length := by simp [head]
  have size := payloadSize h p w n
  refine ⟨?_,?_,?_⟩
  · rw [← head,payload,List.append_assoc,List.append_assoc,List.drop_left]
    simp
  · rw [← middle,payload,List.append_assoc,List.drop_left]
    exact List.take_left' (by simp)
  · rw [← size, List.drop_left]

theorem coinTail (x : Coin) (p : Bytes) (w : x.Widths) (n : p.length ≤ 1638400) :
    ((x.packet p).drop 1638591).take 380 = x.note ∧
    (x.packet p).drop 1638971 = x.tag := by
  have size := payloadSize x.header p (coinHeader x w) n
  have note := w.2.2.2.2.1
  have offset : (payload x.header p ++ x.note).length = 1638971 := by simp [note,size]
  constructor
  · rw [Coin.packet,List.append_assoc,← size,List.drop_left,← note,List.take_left]
  · rw [Coin.packet,← offset,List.drop_left]

theorem dataTail (x : Data) (p : Bytes) (w : x.Widths) (n : p.length ≤ 1638400) :
    ((x.packet p).drop 1638591).take 32 = x.cf ∧
    (x.packet p).drop 1638623 = List.replicate 124 0 := by
  have size := payloadSize x.header p (dataHeader x w) n
  have cf := w.2.2
  have offset : (payload x.header p ++ x.cf).length = 1638623 := by simp [cf,size]
  constructor
  · rw [Data.packet,List.append_assoc,← size,List.drop_left,← cf,List.take_left]
  · rw [Data.packet,← offset,List.drop_left]

#print axioms splitExact
#print axioms coinSlices
#print axioms dataSlices
#print axioms proofOffsets
#print axioms coinTail
#print axioms dataTail

end Ghost.RevealEncoding
