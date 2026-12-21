import Assembly

namespace Ghost.Guard

/-- Writes are recorded newest first. A copy refers to the original calldata.
A reply identifies the output buffer of the corresponding static call. -/
inductive Write where
  | word (off value : Nat)
  | copy (off source bytes : Nat)
  | reply (off bytes : Nat)

structure Message where
  readOnly : Bool
  target : Nat
  value : Nat
  start : Nat
  bytes : Nat
  dest : Nat
  room : Nat
  writes : List Write

structure World where
  size : Nat
  data : Nat → Nat
  number : Nat
  timestamp : Nat
  accept : Message → Bool
  response : Nat → Nat → Nat

structure State where
  stack : List Nat
  writes : List Write
  calls : List Message

def empty : State := ⟨[], [], []⟩

/-- MLOADs in this program are complete words from a call response. Refuse
any unmodelled read, including a partial overlap with a newer write. -/
def readReply (w : World) (i : Nat) : List Write → Option Nat
  | [] => none
  | .reply a n :: rest =>
    if a ≤ i ∧ i + 32 ≤ a + n ∧ (i-a) % 32 = 0 then
      some (w.response a ((i-a) / 32))
    else if i + 32 ≤ a ∨ a + n ≤ i then readReply w i rest else none
  | .word a _ :: rest =>
    if i + 32 ≤ a ∨ a + 32 ≤ i then readReply w i rest else none
  | .copy a _ n :: rest =>
    if i + 32 ≤ a ∨ a + n ≤ i then readReply w i rest else none

def bit (b : Bool) : Nat := if b then 1 else 0

def invoke (w : World) (m : Message) (stack : List Nat) (calls : List Message) : State :=
  ⟨bit (w.accept m) :: stack, if m.room = 0 then m.writes else
    .reply m.dest m.room :: m.writes, m :: calls⟩

def wrap : Nat := 2^256
def shiftLeft (x shift : Nat) : Nat := (x * 2^shift) % wrap
def shiftRight (x shift : Nat) : Nat := x / 2^shift

end Ghost.Guard
