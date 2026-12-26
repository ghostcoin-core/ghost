import HeaderReaders
import Selection
import StepAddition

namespace Ghost.HeaderStep

open Ghost.HeaderParse

inductive Fault where
  | header (why : Error)
  | unknownParent | number | timestampNotAfterParent | timestampOutOfRange
  | difficulty | workOverflow | missingKeyBlock | seal (why : Nat) | tooFarAhead
  deriving DecidableEq

inductive Added where
  | alreadyHeld | sideBranch | extended | reorganised (removed added : Nat)
  deriving DecidableEq

inductive Decision (α : Type) where
  | ok (value : α)
  | error (why : Fault)
  deriving DecidableEq

-- A route is a witness for the parent links already stored in Rust.
structure Block where
  id : Nat
  raw : Bytes
  parent : Nat
  number : Nat
  time : Nat
  total : Nat
  route : Best.Path
  deriving DecidableEq

abbrev Held := List Block

structure State where
  held : Held
  tip : Block
  pin : Nat
  start : Nat
  deriving DecidableEq

structure Inputs where
  now : Nat
  drift : Nat
  required : Nat → Nat → Nat
  seed : Nat → Nat
  key : Nat → Nat → Option Nat
  verify : Bytes → Nat → Nat → Option Nat

def name (h : Parsed) := integer h.fields.digest
def parent (h : Parsed) := integer h.fields.parent
def amount (h : Parsed) := integer h.fields.difficulty
def threshold (c : Inputs) (h : Parsed) := c.required h.fields.number h.fields.timestamp
def keyFor (c : Inputs) (h : Parsed) := c.key (parent h) h.fields.number

def lookup (held : Held) (id : Nat) := held.find? (fun b => b.id == id)

def child (p : Block) (h : Parsed) (total : Nat) : Block :=
  ⟨name h,h.bytes,parent h,h.fields.number,h.fields.timestamp,total,p.route ++ [name h]⟩

def graph (s : State) : Best.Store where
  pin := s.pin
  start := s.start
  number i := ((lookup s.held i).map Block.number).getD 0
  parent i := ((lookup s.held i).map Block.parent).getD 0
  work i := ((lookup s.held i).map Block.total).getD 0

abbrev Outcome := Decision (State × Added)

structure Trace where
  state : State
  added : List Added
  error : Option Fault
  deriving DecidableEq

structure Job where
  header : Parsed
  block : Block
  deriving DecidableEq

end Ghost.HeaderStep
