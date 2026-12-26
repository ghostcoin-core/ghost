import FeeCoin
import ObservedFees

namespace Ghost.AdmissionFees
open CoinAdmission

-- The native adapter makes the public request, observes a successful
-- prover, refreshes the coin and runs the tracked encoder. Return either
-- a launch error, or the requested fee and any subsequent error.
def coinCase (before after : Row) (branch : Nat) :
    Sum Error (Nat × Option RevealEncoding.Fault) :=
  let old := compact before
  let now := compact after
  let price := old.current .coin
  let init : Snapshot :=
    { now := ⟨⟨3,pack 32 9⟩,0,fun _ => none,fun _ _ => .error .header⟩
      recordTip := ⟨3,pack 32 9⟩, recordChain := 1
      coin := ⟨2,price+1000,1,2,11,15,91⟩, state := .settled ⟨4,21⟩
      path := some 0, domain := pack 32 123, opening := some (11,15), price := .error .header }
  let s := coinAt old init
  let t : Terms := ⟨1,if branch = 5 then price-1 else price,77,some 40⟩
  match (run (approval s t)).error with
  | some why => .inl why
  | none =>
    let roots := fun _ => if branch = 1 then some (pack 32 21) else none
    let u := coinAt now { init with
      now := ⟨⟨3,pack 32 16⟩,0,roots,fun _ _ => .error .header⟩
      recordTip := ⟨3,pack 32 (if branch = 4 then 9 else 16)⟩
      coin := {init.coin with marker := if branch = 6 then 16 else 15}
      state := if branch = 3 then .spent else
        .settled ⟨now.tip - 2, if branch = 1 ∨ branch = 2 then 20 else 21⟩ }
    let r : Reply := ⟨true,pack 32 33,List.replicate 380 77,List.replicate 16 79,pack 32 81⟩
    let tx := handoff s u t r
    .inr (value tx.fee,RevealEncoding.first (tx.checks 3))

end Ghost.AdmissionFees
