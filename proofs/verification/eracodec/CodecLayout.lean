-- Projected from the archive, iterator, section reader and Snappy decoder.
import Std

namespace Ghost.EraCodec

def decodedBytes : Nat := 65536
def encodedBytes : Nat := 76490 + 4

inductive Fault where
  | eof
  | other (tag : Nat)
  deriving DecidableEq

-- Source identifies the bounded input section. Scratch represents the
-- contents of decoded storage. Only [lo,hi) is pending output.
structure Decoder where
  source : Nat
  error : Option Fault
  lo : Nat
  hi : Nat
  header : Bool
  scratch : List Nat
  deriving DecidableEq

def fresh (src : Nat) : Decoder := ⟨src, none, 0, 0, false, []⟩
def reset (old : Decoder) (src : Nat) : Decoder :=
  ⟨src, none, 0, 0, false, old.scratch⟩

def privateReuse : Bool := true
def publicReuse : Bool := false

def select (typed : Bool) := if typed then privateReuse else publicReuse

def sectionHeader : Nat := 8
def fields : List Nat := [3, 4, 5, 6]
def successor (off : Int) (size : Nat) := off + (sectionHeader + size : Nat)

def modulus : Nat := 2^64
def archiveLimit : Nat := 8192
def shortFile (bytes : Int) := decide (bytes < 24)
def badCount (count : Nat) := decide (count = 0) || decide (count > archiveLimit)
def shortIndex (bytes : Int) (count : Nat) := decide ((count : Int) > (bytes - 24) / 8)
def tooHigh (start count : Nat) := decide (count - 1 > modulus - 1 - start)
def startWord (bytes : Int) (count : Nat) := bytes - 16 - (count : Int) * 8
def indexBase (bytes : Int) (count : Nat) := bytes - 24 - (count : Int) * 8
def indexWord (bytes : Int) (start count n : Nat) :=
  indexBase bytes count + 16 + ((n - start : Nat) : Int) * 8
def invalidRelative (base delta : Int) := decide (delta < -base) || decide (delta > -8)
def closeOn (owned ok : Bool) := owned && !ok

def contains (start count next : Nat) := decide (next ≥ start) && decide (next - start < count)
def exhausted (start count next : Nat) := !contains start count next
def advance (next : Nat) := (next + 1) % modulus
def number (next : Nat) := (next + modulus - 1) % modulus

def moreIndex : Bool := false
def moreField : Bool := true
def moreSuccess : Bool := true

def reported (failure : Option Fault) :=
  if failure = some .eof then none else failure

end Ghost.EraCodec
