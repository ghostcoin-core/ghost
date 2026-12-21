-- Projected from the selected node's tree reader.
namespace Ghost.Opening.Frontier

def selected (h n i : Nat) :=
  decide (n = 2^h ∨ (((n ||| (n+1)) >>> i) &&& 1) = 1)

end Ghost.Opening.Frontier
