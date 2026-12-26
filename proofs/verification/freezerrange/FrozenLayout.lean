namespace Ghost.FrozenRange

def indexBytes : Nat := 6
def headerBudget : Nat := 2097152

def closed (badIndex badHead badMeta : Bool) : Bool :=
  decide (((badIndex = true) ∨ (badHead = true)) ∨ (badMeta = true))

def outOfBounds (items start hidden count : Nat) : Bool :=
  decide (((items ≤ start) ∨ (hidden > start)) ∨ (count = 0))

def clip (count items start : Nat) : Bool :=
  decide (count > (items - start))

def baseEntry (relative : Nat) : Bool :=
  decide (relative = 0)

def crossing (prev next : Nat) : Bool :=
  decide (prev ≠ next)

def diskStop (index budget used size : Nat) : Bool :=
  decide (((index > 0) ∧ (budget ≠ 0)) ∧ ((used + size) > budget))

def diskFull (budget used : Nat) : Bool :=
  decide ((budget ≠ 0) ∧ (used > budget))

def extendSpan (index selected next file : Nat) : Bool :=
  decide ((index < selected) ∧ (next = file))

def skipSpan (length index entries : Nat) : Bool :=
  decide ((length = 0) ∧ (index < (entries - 1)))

def decodedStop (index budget used size : Nat) : Bool :=
  decide (((index > 0) ∧ (budget ≠ 0)) ∧ ((used + size) > budget))

def headerMismatch (received count : Nat) : Bool :=
  decide (received ≠ count)

def rawView (offset diskSize : Nat) : Nat × Nat × Nat :=
  let stop := (offset + diskSize)
  (offset, stop, stop)

end Ghost.FrozenRange
