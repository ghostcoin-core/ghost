import Observed

namespace Ghost.Opening
namespace Samples

-- Resolve the projected bit columns once for every byte position,
-- including the switch to a new permutation at the rate boundary.
theorem unpackOctet (v : Nat) : octet (fun k => (v >>> k) % 2) = v % 256 := by
  simp only [octet,Nat.shiftRight_eq_div_pow,show 2^0 = 1 by decide,
    show 2^1 = 2 by decide,show 2^2 = 4 by decide,show 2^3 = 8 by decide,
    show 2^4 = 16 by decide,show 2^5 = 32 by decide,show 2^6 = 64 by decide,
    show 2^7 = 128 by decide]
  omega

def atOffset (s : Sample) (r i : Nat) :=
  (s.block (firstRow r i) >>> (8 * (i % blockBytes))) % 256

theorem blockByte (s : Sample) (r i : Nat) :
    readBlock s.trace r i = atOffset s r i := by
  let v := s.block (firstRow r i) >>> (8 * (i % blockBytes))
  have same : ∀ k < 8, s.trace (firstRow r i) (blockBase + 8 * (i % blockBytes) + k) =
      (v >>> k) % 2 := by
    intro k hk
    have size := Nat.mod_lt i (show 0 < blockBytes by decide)
    have range : blockBase + 8 * (i % blockBytes) + k < directionColumn := by
      unfold blockBase blockBytes directionColumn at *
      omega
    have lo : blockBase ≤ blockBase + 8 * (i % blockBytes) + k := by omega
    have hi := Nat.lt_trans range (show directionColumn < carryBase by decide)
    rw [Sample.trace,if_neg (Nat.not_le.mpr hi),if_neg (Nat.ne_of_lt range),if_pos lo]
    rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.shiftRight_add]
  rw [readBlock,show octet (fun k => s.trace (firstRow r i)
      (blockBase + 8 * (i % blockBytes) + k)) = octet (fun k => (v >>> k) % 2) by
    simp only [octet,same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide),
      same 4 (by decide),same 5 (by decide),same 6 (by decide),same 7 (by decide)]]
  rw [unpackOctet,Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt v (by decide : 0 < 256))
    (show 256 < modulus by decide))]
  rfl

def slice (s : Sample) (r start : Nat) : Word :=
  fun i => atOffset s r (start + i)

theorem linkWord (s : Sample) (r start : Nat) : linkAt s.trace r start = slice s r start :=
  funext (fun _ => blockByte _ _ _)

theorem sliceBound (s : Sample) (r start : Nat) : Bytes32 (slice s r start) :=
  fun _ _ => Nat.mod_lt _ (by decide)

theorem bodyWord (s : Sample) (r : Nat) (p : Plan) :
    bodyAt s.trace r p = fun i => atOffset s r (p.fingerprintStart + i.val) :=
  funext (fun _ => blockByte _ _ _)

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.unpackOctet
#print axioms Ghost.Opening.Samples.blockByte
#print axioms Ghost.Opening.Samples.linkWord
#print axioms Ghost.Opening.Samples.bodyWord
