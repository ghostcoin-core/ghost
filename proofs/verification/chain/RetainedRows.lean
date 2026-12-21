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

end Ghost.Supply.Observed
