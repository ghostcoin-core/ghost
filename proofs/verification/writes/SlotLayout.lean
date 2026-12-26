-- Generated from the indexed tree slot layout and selection guards.
import Std

namespace Ghost.Writes.IndexSlots

def depth : Nat := 40
def nodeRows : Nat := 41
def nodeColumns : Nat := 2
def branchRows : Nat := 16
def branchColumns : Nat := 3
def scratch : Nat := 16
def reserve : Nat := 92

def nodeHit (level i : Nat) := decide (i < nodeColumns ∧ level ≤ depth)
def branchHit (id field : Nat) := decide (id < branchRows ∧ field < branchColumns)

inductive Coordinate where
  | count
  | leaf (i field : Nat)
  | node (level i : Nat)
  | indexRoot
  | branch (id field : Nat)
  deriving DecidableEq

def five (i : Nat) : List Nat :=
  [(i >>> 32) % 256, (i >>> 24) % 256, (i >>> 16) % 256, (i >>> 8) % 256, i % 256]

def parts : Coordinate → List Nat
  | .count => [0]
  | .leaf i field => [1] ++ five i ++ [field % 256]
  | .node level i => [2, level % 256] ++ five i
  | .indexRoot => [3]
  | .branch id field => [4] ++ five id ++ [field % 256]

def valueField : Nat := 0
def nextField : Nat := 1
def pointerField : Nat := 2
def extraField : Nat := 3
def bitField : Nat := 0
def childField : Nat := 1

end Ghost.Writes.IndexSlots
