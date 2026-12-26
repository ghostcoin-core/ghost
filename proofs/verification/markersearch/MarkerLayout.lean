-- Generated from the typed markerCount and applyBlock controls.
import SnapshotCount

namespace Ghost.MarkerSearch
open Ghost.Quota

def maxHeight : Nat := 2^64 - 1
def maxPosition : Nat := 2^32 - 1

structure Hint where
  index : Nat
  first : Nat
  after : Nat
  deriving DecidableEq

def cold : Hint := ⟨0,0,0⟩

def bypass (h : Hint) (index : Nat) := decide (h.after = 0 ∨ h.index ≠ index ∨ index = maxHeight)
def pivot (lo hi : Nat) := lo + (hi-lo)/2
def previous (h : Hint) (lo hi : Nat) := decide (lo ≤ h.first ∧ h.first ≤ hi)
def written (h : Hint) (mid : Nat) := decide (h.first ≤ mid ∧ mid < h.after)
def predicted (h : Hint) (mid : Nat) := decide (mid < h.after)
def needsProbe (h : Hint) (lo hi mid : Nat) := !previous h lo hi && !written h mid

def start (index position : Nat) : Hint := ⟨index,position,0⟩
def stage (h : Hint) (index position : Nat) : Hint :=
  if index = h.index then {h with after := position+1} else h

def recordMarker (kind : Nat) := decide (kind = 2 ∨ kind = 3)

def kinds : Nat := 4

structure Address where
  index : Nat
  position : Nat
  deriving DecidableEq

def next (cap : Nat) (s : Address) : Address :=
  if s.position < cap-1 then ⟨s.index,s.position+1⟩
  else if s.index < maxHeight then ⟨s.index+1,0⟩
  else ⟨s.index,0⟩

end Ghost.MarkerSearch
