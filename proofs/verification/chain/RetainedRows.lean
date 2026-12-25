import Combined

namespace Ghost.Supply.Observed

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def initial : Row :=
  (250000000000001000, 0, 0, 0, 0, 0, 0)

def committed : Row :=
  (0, 6923560000000000000, 250000000000001000, 0, 0, 0, 0)

def partialPay : Row :=
  (0, 6923560000000000125, 250000000000001000, 1000, 875, 875, 0)

def settlement : Row :=
  (0, 6923560000000000133, 250000000000001000, 1000, 860, 860, 1)

def replaced : Row :=
  (0, 13847117717349076269, 250000000000001860, 1000, 0, 0, 1)

def innerFailure : Row :=
  (0, 6923560000000000133, 250000000000001000, 1000, 860, 860, 1)

def discarded : Row :=
  (0, 6923560000000000125, 250000000000001000, 1000, 875, 875, 0)

def forfeited : Row :=
  (0, 13847117717349076261, 250000000000001000, 1000, 0, 0, 0)

def reloaded : Row :=
  (0, 13847117717349076261, 250000000000001000, 1000, 0, 0, 0)

-- Only the empty allocation is supported. The projection rejects any entry.
def allocations : List (BitVec 160 × Nat) := []
def genesisHash : Nat := 0x7c89bbc7eaa62e1924c31cad47fa0d00228bd1c88af64a720ce7882e2783605f
def genesisTotals : Nat × Nat × Nat := (0, 0, 0)
def testSchedule : Nat × Nat × Nat × Nat := (30, 6923560000000000000, 200000000000000000, 0)

end Ghost.Supply.Observed
