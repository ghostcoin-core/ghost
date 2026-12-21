import Std

/- Derived from the selected reward program and launch profiles. -/
namespace Ghost.Emission

def one : Nat := 2^128
def factor : Nat := 0xb17217f7d1cf79abc9e3b39803f2f6af
def terms : Nat := 24
def shiftMax : Nat := 255
def lifetime : Nat := 63072000

inductive Profile where
  | fast
  | slow

def spacing : Profile → Nat
  | .fast => 30
  | .slow => 60

def initial : Profile → Nat
  | .fast => 6923560000000000000
  | .slow => 13847120000000000000

def floorReward : Profile → Nat
  | .fast => 200000000000000000
  | .slow => 400000000000000000

def period (p : Profile) := lifetime / spacing p

end Ghost.Emission
