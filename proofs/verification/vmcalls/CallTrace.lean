import CallGas

namespace Ghost.VMCalls

-- A completed frame is a finite interleaving of ordinary debits, calls
-- that return without running bytecode, and nested child frames. The
-- gas returned by a child is derived recursively, never postulated.
inductive FrameGas : Nat → Nat → Nat → Prop
  | halt (depth gas : Nat) : FrameGas depth gas gas
  | spend {depth gas cost left last : Nat}
      (paid : VMMemory.useGas gas cost = some left)
      (tail : FrameGas depth left last) : FrameGas depth gas last
  | skip {p : Parent} {s : Site} {t : Target} {mem : List UInt8} {x : Child} {out : Resume} {last : Nat}
      (paid : Funded s)
      (outside : ∀ q, dispatch s.kind p t s.args ≠ .entered q)
      (resume : parentResult s mem (dispatch s.kind p t s.args) x = some out)
      (tail : FrameGas p.depth out.gas last) : FrameGas p.depth s.gas last
  | invoke {p child : Parent} {s : Site} {t : Target} {mem : List UInt8} {x : Child} {out : Resume} {last : Nat}
      (paid : Funded s)
      (entered : dispatch s.kind p t s.args = .entered child)
      (sub : FrameGas child.depth (grant s) x.left)
      (resume : parentResult s mem (.entered child) x = some out)
      (tail : FrameGas p.depth out.gas last) : FrameGas p.depth s.gas last

theorem frameBound {depth gas last : Nat} (trace : FrameGas depth gas last) : last ≤ gas := by
  induction trace with
  | halt => exact Nat.le_refl _
  | spend paid _ ih =>
    obtain ⟨_,eq⟩ := VMMemory.paid.mp paid
    omega
  | skip paid outside resume _ ih =>
    have less := (resumeGas paid (fun q h => False.elim (outside q h)) resume).1
    omega
  | invoke paid _ _ resume _ child ih =>
    have less := (resumeGas paid (fun _ _ => child) resume).1
    omega

theorem nestedGas {s : Site} {child : Parent} {x : Child} (paid : Funded s)
    (trace : FrameGas child.depth (grant s) x.left) (mem : List UInt8) :
    let r := childResult x
    let out := finish s.kind s.args (debit s) mem r
    out.gas + (grant s - r.credit) + net s = s.gas ∧
      out.gas+100 ≤ s.gas ∧ out.gas < VMMemory.modulus := by
  have bound : Bounded s (.entered child) x := fun _ _ => frameBound trace
  exact (parentGas paid bound (r := childResult x) rfl mem).2

-- Actual entries along a call chain. The parent may have spent
-- additional gas before making its next call.
inductive Descends (p : Parent) (gas : Nat) : Parent → Nat → Nat → Prop
  | root : Descends p gas p gas 0
  | next {q r : Parent} {n available : Nat} {s : Site} {t : Target}
      (steps : Descends p gas q available n)
      (before : s.gas ≤ available) (paid : Funded s)
      (entered : dispatch s.kind q t s.args = .entered r) :
      Descends p gas r (grant s) (n+1)

theorem chainBound {p q : Parent} {gas left n : Nat}
    (start : p.depth ≤ 1025) (trace : Descends p gas q left n) :
    q.depth = p.depth+n ∧ q.depth ≤ 1025 ∧ left+100*n ≤ gas := by
  induction trace with
  | root => exact ⟨rfl,start,by omega⟩
  | next _ _ paid entered ih =>
    have depth := nested entered
    have fee := netCost paid
    omega

theorem depthAtMost {p q : Parent} {gas left n : Nat}
    (start : p.depth = 1) (trace : Descends p gas q left n) :
    n ≤ min 1024 (gas/100) := by
  have bounds := chainBound (by omega) trace
  omega

end Ghost.VMCalls

#print axioms Ghost.VMCalls.frameBound
#print axioms Ghost.VMCalls.nestedGas
#print axioms Ghost.VMCalls.chainBound
#print axioms Ghost.VMCalls.depthAtMost
