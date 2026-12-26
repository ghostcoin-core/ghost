import Std

namespace Ghost.HeadPublication

abbrev Bytes := List Nat

-- The integers are unsigned big-endian labels for opaque hash bytes.
def fixed : Nat → Nat → Bytes
  | 0, _ => []
  | width + 1, n => fixed width (n / 256) ++ [n % 256]

def unpack (bytes : Bytes) := bytes.foldl (fun acc b => acc * 256 + b) 0

def minimal (n : Nat) := (fixed 8 n).dropWhile (· == 0)

structure Head where
  number : Nat
  hash : Nat
  deriving DecidableEq

structure Block where
  head : Head
  transactions : List Nat
  deriving DecidableEq

def Valid (b : Block) :=
  b.head.number < 256^8 ∧ b.head.hash < 256^32 ∧ ∀ t ∈ b.transactions, t < 256^32

inductive Key where
  | header | snap | block | root
  | canonical (number : Nat)
  | tx (hash : Nat)
  deriving DecidableEq

def inRange : Key → Prop
  | .canonical n => n < 256^8
  | .tx h => h < 256^32
  | _ => True

structure Entry where
  key : Key
  value : Bytes
  deriving DecidableEq

abbrev Store := Key → Bytes

def put (s : Store) (entry : Entry) : Store :=
  fun k => if k = entry.key then entry.value else s k

def install (s : Store) (entries : List Entry) := entries.foldl put s

-- Numbers, headers and bodies are successful decoded reads, including any
-- ancient lookup. The storage bridge supplies their values on a retained write.
structure Content where
  number : Nat → Option Nat
  header : Nat → Nat → Option Nat
  body : Nat → Nat → Option Nat
  transactions : Nat → List Nat

structure Location where
  hash : Nat
  number : Nat
  index : Nat
  deriving DecidableEq

inductive Lookup where
  | found (whereAt : Location)
  | missing | indexing
  deriving DecidableEq

-- Unobserved alternatives have no effect on the executed prefix.
inductive Index where
  | moved | invalidated | deleteFailed
  deriving DecidableEq

inductive History where
  | disabled | synced | failed
  deriving DecidableEq

structure Calls where
  putLimit : Option Nat := none
  index : Index := .moved
  batchFailed : Bool := false
  history : History := .disabled
  deriving DecidableEq

inductive Exit where
  | putFailed (index : Nat)
  | deleteFailed | batchFailed | returned
  deriving DecidableEq

inductive Action where
  | newBatch
  | put (entry : Entry)
  | move (head : Head)
  | invalidate
  | submit | ack
  | history (head : Head) (result : History)
  | header (head : Head) | hash (value : Nat) | headerGauge (n : Nat)
  | snap (head : Head) | snapGauge (n : Nat)
  | block (head : Head) | blockGauge (n : Nat)
  deriving DecidableEq

structure Result where
  exit : Exit
  actions : List Action
  deriving DecidableEq

structure Memory where
  header : Head
  hash : Nat
  snap : Head
  block : Head
  safe : Option Head
  finalized : Option Head
  deriving DecidableEq

def effect (m : Memory) : Action → Memory
  | .header h => { m with header := h }
  | .hash v => { m with hash := v }
  | .snap h => { m with snap := h }
  | .block h => { m with block := h }
  | _ => m

def applyActions (m : Memory) (as : List Action) := as.foldl effect m

def promote (m : Memory) (h : Head) :=
  { m with header := h, hash := h.hash, snap := h, block := h }

end Ghost.HeadPublication
