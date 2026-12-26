import HistoryFrameWrite

namespace Ghost.HistoryFrame
open Ghost.Range

def Octets (b : Bytes) := ∀ v ∈ b, v < 256

-- Induct from the least significant byte, mirroring the repository's
-- existing big-endian encoder. The input width includes leading zeros.
theorem reversedBytes (b : Bytes) (ok : Octets b.reverse) :
    read b.reverse < 256^b.reverse.length ∧ be b.reverse.length (read b.reverse) = b.reverse := by
  induction b with
  | nil => decide
  | cons x xs ih =>
    rw [List.reverse_cons] at ok ⊢
    have byte := ok x (by simp)
    obtain ⟨bound,eq⟩ := ih (fun v h => ok v (by simp [h]))
    have sum : read (xs.reverse ++ [x]) = read xs.reverse * 256 + x := by
      simp only [Ghost.Range.read,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [sum,List.length_append,List.length_singleton,Nat.pow_succ,be]
    rw [show (read xs.reverse * 256 + x) / 256 = read xs.reverse by omega,
        show (read xs.reverse * 256 + x) % 256 = x by omega,eq]
    exact ⟨by omega,rfl⟩

theorem originalBytes (b : Bytes) (ok : Octets b) :
    read b < 256^b.length ∧ be b.length (read b) = b := by
  simpa using reversedBytes b.reverse (by simpa using ok)

theorem slotPrefix (b : Bytes) (ok : Octets b) (wide : slotSize ≤ b.length) :
    emitSlot (slotAt b) = b.take slotSize := by
  cases b with
  | nil => simp [slotSize] at wide
  | cons k rest =>
    have good : Octets rest := fun v h => ok v (by simp [h])
    have left := (originalBytes (rest.take 8) (fun v h => good v (List.mem_of_mem_take h))).2
    have right := (originalBytes ((rest.drop 8).take 4)
      (fun v h => good v (List.mem_of_mem_drop (List.mem_of_mem_take h)))).2
    simp [slotSize] at wide
    rw [show (rest.take 8).length = 8 by rw [List.length_take]; omega] at left
    rw [show ((rest.drop 8).take 4).length = 4 by rw [List.length_take,List.length_drop]; omega] at right
    change k :: (be 8 (read (rest.take 8)) ++ be 4 (read ((rest.drop 8).take 4))) =
      k :: rest.take (8+4)
    rw [left,right,List.take_add]

theorem recoverPayload (n : Nat) (b : Bytes) (ok : Octets b) (size : b.length = n*slotSize) :
    (fill n b).flatMap emitSlot = b := by
  induction n generalizing b with
  | zero => simp at size; simp [fill,size]
  | succ n ih =>
    have wide : slotSize ≤ b.length := by rw [size,Nat.succ_mul]; omega
    have cut : (step b).length = n * slotSize := by
      rw [step,List.length_drop,size,Nat.succ_mul,Nat.add_sub_cancel]
    have remaining : Octets (step b) := fun v h => ok v (List.mem_of_mem_drop h)
    rw [fill,List.flatMap_cons,slotPrefix _ ok wide,ih _ remaining cut,step,List.take_append_drop]

theorem slotsBytes (b : Bytes) (ok : Octets b) (size : b.length = rowCount b.length*slotSize) :
    ((decodeSlots b).getD []).flatMap emitSlot = b := by
  unfold decodeSlots
  split
  · rename_i empty
    simp at empty
    simp [empty]
  · exact recoverPayload _ _ ok size

theorem reencode (enc : Bytes) (ok : Octets enc) (height : Nat) (rows : Slots)
    (accepted : decodeBlock enc = .ok (height,rows)) :
    encode height (rows.getD []) = enc := by
  cases legal : badSize enc.length with
  | true => rw [invalidLength _ legal] at accepted; cases accepted
  | false =>
    have lengths := frameLength enc legal
    have header := (originalBytes (enc.take headerSize)
      (fun v h => ok v (List.mem_of_mem_take h))).2
    rw [lengths.2] at header
    have body := slotsBytes (payload enc) (fun v h => ok v (List.mem_of_mem_drop h)) lengths.1
    simp [decodeBlock,blockFrame,legal,Result.map] at accepted
    rw [← accepted.1,← accepted.2,encode,numberOf,header,body]
    exact List.take_append_drop headerSize enc

#print axioms reversedBytes
#print axioms originalBytes
#print axioms slotPrefix
#print axioms recoverPayload
#print axioms slotsBytes
#print axioms reencode

end Ghost.HistoryFrame
