-- Observed in the selected node, with warm addresses sorted only for comparison.
import SelectorLayout

namespace Ghost.TxGate

structure SelectorObservation where
  enabled198 : Bool
  enabled2565 : Bool
  enabled152 : Bool
  calls : List Nat
  warm : List Nat
  hits : List (Option SelectedContract)
deriving DecidableEq, Repr

def observedSelectors : List SelectorObservation := [
  ⟨false, false, false, [198, 152], [1, 2, 3, 4, 6, 7, 8, 10, 81], [none, some (.base 1), some (.base 2), some (.base 3), some (.base 4), none, some (.base 6), some (.base 7), some (.base 8), none, some (.base 10), some (.base 81), none]⟩,
  ⟨true, false, false, [198, 2565, 152], [1, 2, 3, 4, 5, 6, 7, 8, 10, 81], [none, some (.base 1), some (.base 2), some (.base 3), some (.base 4), some (.modExp false), some (.base 6), some (.base 7), some (.base 8), none, some (.base 10), some (.base 81), none]⟩,
  ⟨false, true, false, [198, 152], [1, 2, 3, 4, 6, 7, 8, 10, 81], [none, some (.base 1), some (.base 2), some (.base 3), some (.base 4), none, some (.base 6), some (.base 7), some (.base 8), none, some (.base 10), some (.base 81), none]⟩,
  ⟨true, true, false, [198, 2565, 152], [1, 2, 3, 4, 5, 6, 7, 8, 10, 81], [none, some (.base 1), some (.base 2), some (.base 3), some (.base 4), some (.modExp true), some (.base 6), some (.base 7), some (.base 8), none, some (.base 10), some (.base 81), none]⟩,
  ⟨false, false, true, [198, 152], [1, 2, 3, 4, 6, 7, 8, 9, 10, 81], [none, some (.base 1), some (.base 2), some (.base 3), some (.base 4), none, some (.base 6), some (.base 7), some (.base 8), some .blake, some (.base 10), some (.base 81), none]⟩,
  ⟨true, false, true, [198, 2565, 152], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 81], [none, some (.base 1), some (.base 2), some (.base 3), some (.base 4), some (.modExp false), some (.base 6), some (.base 7), some (.base 8), some .blake, some (.base 10), some (.base 81), none]⟩,
  ⟨false, true, true, [198, 152], [1, 2, 3, 4, 6, 7, 8, 9, 10, 81], [none, some (.base 1), some (.base 2), some (.base 3), some (.base 4), none, some (.base 6), some (.base 7), some (.base 8), some .blake, some (.base 10), some (.base 81), none]⟩,
  ⟨true, true, true, [198, 2565, 152], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 81], [none, some (.base 1), some (.base 2), some (.base 3), some (.base 4), some (.modExp true), some (.base 6), some (.base 7), some (.base 8), some .blake, some (.base 10), some (.base 81), none]⟩
]

end Ghost.TxGate
