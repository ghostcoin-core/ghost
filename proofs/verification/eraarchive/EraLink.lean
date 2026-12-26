import EraTrace
import CodecValues

namespace Ghost.EraArchive
open Ghost.ReceiptImport

-- Observations tied to the same decoded block and receipts, regardless
-- of whether buffers are fresh or reused for the next record.
structure Inspect where
  size : Block → Group → Nat
  body : Block → Bool
  uncles : Block → Bool
  receipts : Block → Group → Bool

def toRow (v : Inspect) (idx : Nat) (b : Block) (gs : Group) (total : Nat) : Row :=
  ⟨⟨(b, gs), v.size b gs⟩, idx, total, v.body b, v.uncles b, v.receipts b gs⟩

structure Source where
  start : Nat
  count : Nat
  digest : Bool
  calls : List EraCodec.Call

variable {H B E : Type} (d : EraCodec.Decoding H B Block Group E) (v : Inspect)

def steps (reuse : Bool) (s : Source) :=
  if reuse then EraCodec.run true none s.start s.calls else EraCodec.reference s.start s.calls

def decodeFile (reuse : Bool) (s : Source) : Option Input := do
  let rows ← EraCodec.collect (EraCodec.makeRow d (toRow v)) (steps reuse s)
  pure ⟨s.digest, true, s.count, rows⟩

def decodeFiles (reuse : Bool) : List Source → Option (List Input)
  | [] => some []
  | s :: ss => do
    let a ← decodeFile d v reuse s
    let rest ← decodeFiles reuse ss
    pure (a :: rest)

theorem decodedRow (idx : Nat) (s : EraCodec.Streams EraCodec.Start) (h : H) (b : B)
    (gs : Group) (total : Nat)
    (head : d.header s.header = .ok h) (body : d.body s.body = .ok b)
    (group : d.receipts s.receipts = .ok gs) (td : d.total s.difficulty = .ok total) :
    EraCodec.makeRow d (toRow v) idx s = some (toRow v idx (d.block h b) gs total) :=
  EraCodec.rowValue d (toRow v) idx s h b gs total head body group td

theorem oneEquivalent (s : Source) : decodeFile d v true s = decodeFile d v false s := by
  simp [decodeFile, steps, EraCodec.samePairedRows]

theorem readerEquivalent (ss : List Source) :
    decodeFiles d v true ss = decodeFiles d v false ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [decodeFiles, decodeFiles, oneEquivalent, ih]

theorem outputSize (start : Nat) (cs : List EraCodec.Call) :
    (EraCodec.reference start cs).length = cs.length := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih => simp [EraCodec.reference, ih]

theorem oneCount (s : Source) (a : Input) (read : decodeFile d v true s = some a) :
    a.count = s.count ∧ a.digest = s.digest ∧ a.complete = true ∧
    s.calls.length = a.rows.length + 1 := by
  rw [oneEquivalent] at read
  simp only [decodeFile, steps, Bool.false_eq_true, if_false] at read
  obtain ⟨rs, collected, eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  have count := EraCodec.exactlyOneStop _ _ _ collected
  rw [outputSize] at count
  exact ⟨rfl, rfl, rfl, count⟩

theorem acceptedFileCount (s : Source) (a : Input) (read : decodeFile d v true s = some a)
    (f : Nat) (c : Cursor) (ok : openFile f c a) :
    s.digest = true ∧ 0 < s.count ∧ s.count ≤ fileCap ∧
    s.calls.length = s.count + 1 := by
  have ⟨same, hash, _, count⟩ := oneCount d v s a read
  obtain ⟨good, nonzero, bound, _, size, _⟩ := ok
  rw [size, same] at count
  exact ⟨hash.symm.trans good, same ▸ nonzero, same ▸ bound, count⟩

#print axioms decodedRow
#print axioms oneEquivalent
#print axioms readerEquivalent
#print axioms outputSize
#print axioms oneCount
#print axioms acceptedFileCount

end Ghost.EraArchive
