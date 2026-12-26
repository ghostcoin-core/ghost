-- Generated from the typed block frame, slot loop and coverage gates.
import NodeFormat

namespace Ghost.HistoryFrame
open Ghost.Range

def headerSize : Nat := 8
def slotSize : Nat := 13
def headSize : Nat := 40

def badSize (size : Nat) := decide (size < 8 ∨ (size-8) % slotSize ≠ 0)
def badHead (size : Nat) := decide (size ≠ headSize)
def behind (tip number : Nat) := decide (tip < number)
def wrongNumber (applied number : Nat) := decide (applied ≠ number)
def rowCount (size : Nat) := size / slotSize

structure Slot where
  kind : Nat
  tree : Nat
  position : Nat
  deriving DecidableEq

def numberOf (enc : Bytes) := read (enc.take headerSize)
def payload (enc : Bytes) := enc.drop 8

def slotAt (b : Bytes) : Slot :=
  ⟨b.headD 0,read ((b.drop 1).take 8),read ((b.drop 9).take 4)⟩

def step (b : Bytes) := b.drop slotSize

def emitSlot (s : Slot) : Bytes := s.kind :: (be 8 s.tree ++ be 4 s.position)

def encode (number : Nat) (slots : List Slot) :=
  be headerSize number ++ slots.flatMap emitSlot

end Ghost.HistoryFrame
