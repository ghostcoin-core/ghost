-- Projected from the selected node's tree reader.
namespace Ghost.Opening.Frontier

def selected (h n i : Nat) :=
  decide (n = 2^h ∨ (((n ||| (n+1)) >>> i) &&& 1) = 1)

-- The bit width is fixed by the Go trailing-zero operation. A zero
-- word scans to the limit. Depth is clamped before indexing the table.
def clearRun (n i : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => if ((n >>> i) &&& 1) = 0 then clearRun n (i+1) w + 1 else 0

def firstLevel (h n : Nat) := min h (clearRun n 0 64)

end Ghost.Opening.Frontier
