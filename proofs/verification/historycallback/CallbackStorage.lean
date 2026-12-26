import CallbackLayout

namespace Ghost.HistoryCallback
open Ghost.ReceiptFields

-- The outer RLP framing, including malformed lists and trailing bytes,
-- is shared. A failed structural decode has no rows. Failure details are
-- supplied by the original decoder on precisely that input.
structure Source where
  bytes : Nat
  framed : Option (List Stored)
  deriving DecidableEq

abbrev Bloom := Raw → Nat

structure Decoded where
  raw : Raw
  bloom : Option Nat
  deriving DecidableEq

def decode (makeBloom : Bool) (bloom : Bloom) :
    List Stored → Option (List Decoded)
  | [] => some []
  | x::xs => do
    let status ← nodeStatus x.tag
    let r : Raw := ⟨status,x.total,x.logs⟩
    let out := Decoded.mk r (if makeBloom then some (bloom r) else none)
    let rest ← decode makeBloom bloom xs
    return out::rest

def ordinary (bloom : Bloom) (s : Source) := s.framed.bind (decode true bloom)

structure Read where
  result : Option (List Decoded)
  fallback : Bool
  deriving DecidableEq

def forHistory (bloom : Bloom) (count : Nat) (s : Source) : Read :=
  let standard : Read := ⟨ordinary bloom s,true⟩
  if attempt count s.bytes then
    match s.framed.bind (decode false bloom) with
    | some rows => ⟨some rows,false⟩
    | none => standard
  else standard

def decorate (makeBloom : Bool) (bloom : Bloom) (r : Raw) : Decoded :=
  ⟨r,if makeBloom then some (bloom r) else none⟩

def fields (rows : Option (List Decoded)) := rows.map (List.map Decoded.raw)

theorem sameGate (flag : Bool) (bloom : Bloom) (xs : List Stored) :
    decode flag bloom xs = (unpack xs).map (List.map (decorate flag bloom)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases gate : nodeStatus x.tag <;> cases later : unpack xs <;>
      simp [decode,unpack,fresh,gate,ih,later,decorate]

theorem sameStored (flag : Bool) (bloom : Bloom) (s : Source) :
    s.framed.bind (decode flag bloom) =
      (readRaw s.framed).map (List.map (decorate flag bloom)) := by
  cases s.framed with
  | none => rfl
  | some xs => exact sameGate _ _ _

theorem strip (flag : Bool) (bloom : Bloom) (xs : List Raw) :
    (xs.map (decorate flag bloom)).map Decoded.raw = xs := by
  simp [List.map_map,Function.comp_def,decorate]

theorem ordinaryBlooms (bloom : Bloom) (s : Source) (xs : List Raw)
    (ok : readRaw s.framed = some xs) :
    ordinary bloom s = some (xs.map (fun r => ⟨r,some (bloom r)⟩)) := by
  rw [ordinary,sameStored,ok]
  rfl

theorem guarded (bloom : Bloom) (count : Nat) (s : Source) (xs : List Raw)
    (ok : readRaw s.framed = some xs) (guard : attempt count s.bytes = true) :
    forHistory bloom count s = ⟨some (xs.map (fun r => ⟨r,none⟩)),false⟩ := by
  rw [forHistory]
  simp only [guard,if_true,sameStored,ok]
  rfl

theorem retryOriginal (bloom : Bloom) (count : Nat) (s : Source)
    (refused : attempt count s.bytes = false ∨ readRaw s.framed = none) :
    forHistory bloom count s = ⟨ordinary bloom s,true⟩ := by
  unfold forHistory
  rcases refused with no|bad
  · simp [no]
  · simp [sameStored,bad]

theorem exactFields (bloom : Bloom) (count : Nat) (s : Source) :
    fields (forHistory bloom count s).result = readRaw s.framed ∧
    fields (ordinary bloom s) = readRaw s.framed := by
  cases ok : readRaw s.framed with
  | none =>
    rw [retryOriginal _ _ _ (Or.inr ok)]
    simp [fields,ordinary,sameStored,ok]
  | some xs =>
    cases guard : attempt count s.bytes with
    | true =>
      rw [guarded _ _ _ _ ok guard]
      simp [fields,ordinary,sameStored,ok,Function.comp_def,decorate]
    | false =>
      rw [retryOriginal _ _ _ (Or.inl guard)]
      simp [fields,ordinary,sameStored,ok,Function.comp_def,decorate]

theorem validRows (bloom : Bloom) (count : Nat) (bytes : Nat) (xs : List Stored) :
    (forHistory bloom count ⟨bytes,some xs⟩).result.isSome = true ↔
    ∀ x ∈ xs, validTag x.tag := by
  have same := (exactFields bloom count ⟨bytes,some xs⟩).1
  rw [← unpackIff]
  have projected := congrArg Option.isSome same
  simpa [fields,readRaw] using projected

#print axioms sameGate
#print axioms sameStored
#print axioms strip
#print axioms ordinaryBlooms
#print axioms guarded
#print axioms retryOriginal
#print axioms exactFields
#print axioms validRows

end Ghost.HistoryCallback
