import CodecLayout

namespace Ghost.EraCodec

structure Start where
  source : Nat
  error : Option Fault
  lo : Nat
  hi : Nat
  header : Bool
  pending : List Nat
  deriving DecidableEq

def visible (r : Decoder) : Start :=
  ⟨r.source, r.error, r.lo, r.hi, r.header, (r.scratch.drop r.lo).take (r.hi - r.lo)⟩

theorem newState (src : Nat) : visible (fresh src) = ⟨src, none, 0, 0, false, []⟩ := rfl

theorem resetState (r : Decoder) (src : Nat) :
    visible (reset r src) = visible (fresh src) := rfl

theorem retained (r : Decoder) (src : Nat) : (reset r src).scratch = r.scratch := rfl

theorem discard (r : Decoder) (src : Nat) :
    (visible (reset r src)).pending = [] ∧ (reset r src).error = none := by
  rw [resetState, newState]
  exact ⟨rfl,rfl⟩

-- Model a decoder as a deterministic function of its section and
-- observable state. Prior errors and buffered bytes may be arbitrary.
def openReader (old : Option Decoder) (src : Nat) : Decoder :=
  match old with
  | none => fresh src
  | some r => reset r src

theorem opened (old : Option Decoder) (src : Nat) :
    visible (openReader old src) = visible (fresh src) := by
  cases old <;> simp [openReader, resetState]

theorem sameDecode {α : Type} (decode : Start → α) (old : Option Decoder) (src : Nat) :
    decode (visible (openReader old src)) = decode (visible (fresh src)) := by
  rw [opened]

structure Streams (α : Type) where
  header : α
  body : α
  receipts : α
  difficulty : Nat
  deriving DecidableEq

def Streams.map {α β : Type} (f : α → β) (r : Streams α) : Streams β :=
  ⟨f r.header, f r.body, f r.receipts, r.difficulty⟩

def previous (typed : Bool) (old : Option (Streams Decoder)) :=
  if select typed then old else none

theorem rawFresh (old : Option (Streams Decoder)) : previous false old = none := rfl

theorem typedPrivate (old : Option (Streams Decoder)) : previous true old = old := rfl

def bind (typed : Bool) (old : Option (Streams Decoder)) (s : Streams Nat) : Streams Decoder :=
  let prior := previous typed old
  ⟨openReader (prior.map Streams.header) s.header, openReader (prior.map Streams.body) s.body,
   openReader (prior.map Streams.receipts) s.receipts, s.difficulty⟩

theorem eachStream (typed : Bool) (old : Option (Streams Decoder)) (s : Streams Nat) :
    (bind typed old s).map visible = s.map (fun src => visible (fresh src)) := by
  simp [bind, Streams.map, opened]

theorem rawIndependent (old : Option (Streams Decoder)) (s : Streams Nat) :
    bind false old s = s.map fresh := by
  simp [bind, rawFresh, Streams.map, openReader]

theorem typedBuffers (old : Streams Decoder) (s : Streams Nat) :
    (bind true (some old) s).header.scratch = old.header.scratch ∧
    (bind true (some old) s).body.scratch = old.body.scratch ∧
    (bind true (some old) s).receipts.scratch = old.receipts.scratch ∧
    (bind true (some old) s).difficulty = s.difficulty := by
  simp [bind, typedPrivate, openReader, retained]

#print axioms newState
#print axioms resetState
#print axioms retained
#print axioms discard
#print axioms opened
#print axioms sameDecode
#print axioms rawFresh
#print axioms typedPrivate
#print axioms eachStream
#print axioms rawIndependent
#print axioms typedBuffers

end Ghost.EraCodec
