import FeeData
import ObservedFees

namespace Ghost.AdmissionFees
open DataAdmission RevealEncoding

-- The supplied 16-byte amount is read back from the compiled offer.
-- Recompute it before evaluating both the release and submission gates.
def dataCase (before after : Row) (branch : Nat) (purpose : Purpose) (a : Amount) :
    Option (Sum Error (Nat × Option Fault)) :=
  let old := compact before
  let now := compact after
  let word := fun b => List.replicate 32 b
  let init : Snapshot :=
    { now := ⟨⟨3,word 9⟩,0,fun _ => none,fun _ _ => .error .header⟩
      recordTip := ⟨3,word 9⟩, spent := false, chainId := List.replicate 7 0 ++ [1]
      genesis := (List.range 32).map fun n => (123+n).toUInt8
      root := word 11, marker := word 10, fingerprint := word 18, owns := branch != 5 }
  let s := dataAt old init
  let t : Terms := ⟨purpose,List.replicate 20 29,a⟩
  if quote .data old none ≠ .fee (HeaderParse.integer a.val) then none else
  match (run (release s t)).reason with
  | some why => some (.inl why)
  | none =>
    let u := dataAt now { init with
      now := ⟨⟨3,word 16⟩,0,fun _ => none,fun _ _ => .error .header⟩
      recordTip := ⟨3,word (if branch = 4 then 9 else 16)⟩
      root := word (if branch = 1 then 12 else 11)
      fingerprint := word (if branch = 2 then 19 else 18)
      marker := word (if branch = 6 then 22 else 10), spent := branch == 3 }
    let tx := handoff s u t
    some (.inr (HeaderParse.integer tx.fee,RevealEncoding.first (tx.checks 3)))

end Ghost.AdmissionFees
