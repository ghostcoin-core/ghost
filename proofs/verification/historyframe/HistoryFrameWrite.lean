import HistorySlots

namespace Ghost.HistoryFrame
open Ghost.Range

-- All fields fit their Go types. Kind 0..255 is a byte in this format.
-- The consumer determines which of those values have meaning.
def Fits (s : Slot) := s.kind < 256 ∧ s.tree < 256^8 ∧ s.position < 256^4

def Valid (slots : List Slot) := ∀ s ∈ slots, Fits s

theorem slotLength (s : Slot) : (emitSlot s).length = slotSize := by
  simp [emitSlot,sizeOfBE,slotSize]

theorem payloadLength (slots : List Slot) :
    (slots.flatMap emitSlot).length = slots.length * slotSize := by
  induction slots with
  | nil => simp
  | cons s ss ih => simp [slotLength,ih,Nat.succ_mul,Nat.add_comm]

theorem encodedLength (number : Nat) (slots : List Slot) :
    (encode number slots).length = headerSize + slots.length * slotSize := by
  rw [encode,List.length_append,sizeOfBE,payloadLength]

theorem slotBytes (s : Slot) (fits : Fits s) : ∀ b ∈ emitSlot s, b < 256 := by
  intro b member
  rw [emitSlot,List.mem_cons,List.mem_append] at member
  rcases member with eq | tree | position
  · exact eq ▸ fits.1
  · exact bytesOnly _ _ _ tree
  · exact bytesOnly _ _ _ position

theorem slotRead (s : Slot) (tail : Bytes) (fits : Fits s) :
    slotAt (emitSlot s ++ tail) = s ∧ step (emitSlot s ++ tail) = tail := by
  have k : (emitSlot s ++ tail).headD 0 = s.kind := rfl
  have tree : ((emitSlot s ++ tail).drop 1).take 8 = be 8 s.tree := by
    change ((be 8 s.tree ++ be 4 s.position) ++ tail).take 8 = _
    rw [List.append_assoc,List.take_left' (sizeOfBE 8 s.tree)]
  have pos : ((emitSlot s ++ tail).drop 9).take 4 = be 4 s.position := by
    change (((be 8 s.tree ++ be 4 s.position) ++ tail).drop 8).take 4 = _
    rw [List.append_assoc,List.drop_left' (sizeOfBE 8 s.tree),List.take_left' (sizeOfBE 4 s.position)]
  constructor
  · rw [slotAt,k,tree,pos,readBE fits.2.1,readBE fits.2.2]
  · exact List.drop_left' (slotLength s)

theorem readRows (slots : List Slot) (valid : Valid slots) :
    fill slots.length (slots.flatMap emitSlot) = slots := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨first,rest⟩ := slotRead s (ss.flatMap emitSlot) (valid s (by simp))
    have tail := ih (fun r h => valid r (by simp [h]))
    rw [List.length_cons,List.flatMap_cons,fill,first,rest,tail]

def nilOrSlots (slots : List Slot) : Slots :=
  if slots.length = 0 then none else some slots

theorem readAll (slots : List Slot) (valid : Valid slots) :
    decodeSlots (slots.flatMap emitSlot) = nilOrSlots slots := by
  have count : rowCount (slots.length * slotSize) = slots.length := by
    unfold rowCount slotSize
    omega
  rw [decodeSlots,payloadLength,count,readRows _ valid]
  simp [nilOrSlots,slotSize,Nat.mul_eq_zero]

theorem headerRead (number : Nat) (slots : List Slot) (fits : number < 256^8) :
    blockFrame (encode number slots) = .ok (number,slots.flatMap emitSlot) := by
  have legal := (exactSize _).mpr ⟨slots.length,encodedLength number slots⟩
  have width : (be headerSize number).length = 8 := sizeOfBE _ _
  rw [blockFrame,if_neg (by simp [legal]),numberOf,payload,encode,
      List.take_left' (sizeOfBE headerSize number),List.drop_left' width]
  have n : read (be headerSize number) = number := readBE fits
  rw [n]

theorem blockRoundTrip (number : Nat) (slots : List Slot) (fits : number < 256^8)
    (valid : Valid slots) :
    decodeBlock (encode number slots) = .ok (number,nilOrSlots slots) := by
  rw [decodeBlock,headerRead _ _ fits,Result.map]
  simp [readAll _ valid]

theorem oldRoundTrip (number : Nat) (slots : List Slot) (fits : number < 256^8)
    (valid : Valid slots) :
    oldDecode (encode number slots) = .ok (number,nilOrSlots slots) := by
  rw [← sameDecode,blockRoundTrip _ _ fits valid]

#print axioms slotLength
#print axioms payloadLength
#print axioms encodedLength
#print axioms slotBytes
#print axioms slotRead
#print axioms readRows
#print axioms readAll
#print axioms headerRead
#print axioms blockRoundTrip
#print axioms oldRoundTrip

end Ghost.HistoryFrame
