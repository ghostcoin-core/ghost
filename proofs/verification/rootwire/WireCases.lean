import ProofRoute

namespace Ghost.RootWire

def shapeOK (s : Nat × Nat × Nat × Nat) :=
  let (tag,chain,count,size) := s
  let p := if tag = 1 then Path.bundle else Path.payment
  chain < 2^64 && code p == tag && fits p size && entries p size == count

theorem lengths : samples.all shapeOK = true ∧ samples.length = 8 ∧
    (samples.map fun r => r.2.2.2).sum = prefixes ∧ prefixes = 7478 := by decide +kernel

theorem widthsOnly :
    fits .bundle 55031 = true ∧ fits .payment 55031 = true ∧
    entries .bundle 55031 = 84 ∧ entries .payment 55031 = 655 := by decide

theorem maxCount (p : Path) :
    fits p (byteCount p (2^32-1)) = true ∧ fits p (byteCount p (2^32)) = false := by
  cases p <;> decide

def key (p : Path) := [code p,0,0,0] ++ List.replicate 120 0

theorem gate (p : Path) : pathGate p (key p) = true := by cases p <;> decide

theorem both (p : Path) (chain : Nat) (n : Nat) (h : 0 < n) (small : n < 2^32) :
    let d := frame chain (List.replicate n (List.replicate (width p) 7))
    request p (key p) (serialize d) = some d := by
  dsimp only
  rw [request,gate,if_pos rfl]
  apply decodeNode
  simp [validItems,h,small]

end Ghost.RootWire

#print axioms Ghost.RootWire.lengths
#print axioms Ghost.RootWire.widthsOnly
#print axioms Ghost.RootWire.maxCount
#print axioms Ghost.RootWire.gate
#print axioms Ghost.RootWire.both
