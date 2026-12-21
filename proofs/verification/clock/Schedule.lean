import Std

-- Read from the pinned consensus rules with project.py.
namespace Ghost.Clock

inductive Profile where
  | fast
  | slow
  deriving DecidableEq

def interval : Profile → Nat
  | .fast => 30
  | .slow => 60

def start : Profile → Nat
  | .fast => 2^24
  | .slow => 2^25

def minimum : Nat := 2^17
def halfLife : Nat := 3600
def drift : Nat := 30
def cutoff : Nat := 2^63
def radix : Nat := 2^16
def c1 : Nat := 195766423245049
def c2 : Nat := 971821376
def c3 : Nat := 5127
def roundUp : Nat := 2^47
def maxValue : Nat := 2^256 - 1

end Ghost.Clock
