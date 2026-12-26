import CodecHistory

namespace Ghost.EraCodec

-- Each fresh stream allocates the two backing buffers in NewReader.
-- Count successful sections only. Allocation rounding, decoded values,
-- file sections, and total difficulty are outside this count.
def freshCount {α : Type} (old : Option α) : Nat :=
  match old with
  | none => 1
  | some _ => 0

def created (typed : Bool) (old : Option (Streams Decoder)) :=
  let readers := previous typed old
  freshCount (readers.map Streams.header) + freshCount (readers.map Streams.body) +
    freshCount (readers.map Streams.receipts)

def allocations (typed : Bool) (old : Option (Streams Decoder)) : List (Streams Nat) → Nat
  | [] => 0
  | s::ss =>
    created typed old + allocations typed (some (bind typed old s)) ss

theorem cold (typed : Bool) : created typed none = 3 := by cases typed <;> rfl

theorem warm (prior : Streams Decoder) : created true (some prior) = 0 := rfl

theorem freshRaw (prior : Option (Streams Decoder)) : created false prior = 3 := rfl

theorem reused (prior : Streams Decoder) (records : List (Streams Nat)) :
    allocations true (some prior) records = 0 := by
  induction records generalizing prior with
  | nil => rfl
  | cons s ss ih => rw [allocations,warm,ih]

theorem typedCount (s : Streams Nat) (rest : List (Streams Nat)) :
    allocations true none (s::rest) = 3 := by rw [allocations, cold, reused]

theorem rawCount (prior : Option (Streams Decoder)) (records : List (Streams Nat)) :
    allocations false prior records = 3 * records.length := by
  induction records generalizing prior with
  | nil => rfl
  | cons s ss ih =>
    rw [allocations, freshRaw, ih, List.length_cons]
    omega

def scratchBytes (typed : Bool) (records : List (Streams Nat)) :=
  allocations typed none records * (decodedBytes + encodedBytes)

theorem sameStartup (s : Streams Nat) :
    scratchBytes true [s] = scratchBytes false [s] := rfl

theorem payloadBuffers (s : Streams Nat) (rest : List (Streams Nat)) :
    scratchBytes true (s::rest) = 426090 ∧
    scratchBytes false (s::rest) = 426090 * (rest.length + 1) := by
  unfold scratchBytes
  rw [typedCount,rawCount,List.length_cons]
  unfold decodedBytes encodedBytes
  omega

theorem batch (s : Streams Nat) (rest : List (Streams Nat)) (n : rest.length = 511) :
    scratchBytes true (s::rest) = 426090 ∧ scratchBytes false (s::rest) = 218158080 := by
  rw [(payloadBuffers s rest).1,(payloadBuffers s rest).2,n]
  decide

#print axioms cold
#print axioms warm
#print axioms freshRaw
#print axioms reused
#print axioms typedCount
#print axioms rawCount
#print axioms sameStartup
#print axioms payloadBuffers
#print axioms batch

end Ghost.EraCodec
