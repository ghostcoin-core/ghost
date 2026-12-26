-- Generated from SortedWitnessesLimited and its node readers.
import Std

namespace Ghost.SortedWitness

def height : Nat := 40
def outside (p n : Nat) := decide (p ≥ n)
def inRow (p n : Nat) := decide (p < n)
def nextWidth (n : Nat) := (n+1)/2
def left (i : Nat) := 2*i
def right (i : Nat) := 2*i+1
def parentOf (i : Nat) := i >>> 1
def first (i : Nat) := i <<< 1
def second (i : Nat) := (i <<< 1) ||| 1
def sibling (p : Nat) := p ^^^ 1
def step (p : Nat) := p >>> 1
def matching (stored built : Nat) := decide (stored = built)
def witnessBytes (payload index path : List Nat) := payload ++ index ++ path

end Ghost.SortedWitness
