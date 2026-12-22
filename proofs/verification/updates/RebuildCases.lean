import Rebuild
open Ghost.Updates

def spec : BuildInput := ⟨31,11,47,9⟩
def programs : ProgramDigests := ⟨1,2⟩
def firstRead := completeRead spec programs

-- Use the same named file order as project.py. A missing file has no label.
def labels : List (Option Nat) := [none,some 1,some 2]
def readings : List BuildRead :=
  labels.flatMap fun n => labels.map fun d => ⟨spec,11,11,9,9,n,d⟩

def crossJob : List Bool :=
  readings.flatMap fun a => readings.map fun b => (compareBuilds spec a b []).isSome

def observed : List Bool := [
  false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false,
  false, false, false, false, true, false, false, false, false,
  false, false, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, false, false, false, true]

example : crossJob = observed := by decide
