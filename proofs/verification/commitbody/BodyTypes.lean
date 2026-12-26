import BodyShared

/- The preparation boundary supplies public bytes. This layer never
   generates keys, samples randomness, encrypts a note or computes a hash. -/
namespace Ghost.CommitBody
open Opening

abbrev Wire := List Nat

structure Parts where
  fp : Wire
  salt : Wire
  note : Wire
  tag : Wire
  deriving DecidableEq

def fields (d : Deposit) : Parts :=
  ⟨rawBytes d.fp, rawBytes d.salt, rawBytes d.note, rawBytes d.lookup⟩

def Sized (p : Parts) :=
  p.fp.length = 32 ∧ p.salt.length = 16 ∧ p.note.length = 380 ∧ p.tag.length = 16

def Octets (xs : Wire) := ∀ x ∈ xs, x < 256

def piece (xs : Wire) (lo hi : Nat) := (xs.drop lo).take (hi - lo)

def unsigned16 (xs : Wire) := xs[0]?.getD 0 * 256 + xs[1]?.getD 0

def nonzero (xs : Wire) := xs.any (· != 0)

-- A split_at_mut followed by copy_from_slice requires both a sufficient
-- remainder and the exact source width. The last copy consumes the tail.
abbrev Copies := List (Nat × Wire)

def fits : Nat → Copies → Prop
  | n, [] => n = 0
  | n, (k, bs) :: rest => k ≤ n ∧ bs.length = k ∧ fits (n - k) rest

def flatten (xs : Copies) := (xs.map Prod.snd).flatten

inductive Outcome where
  | skip | intrinsic | gas | frame | zeroF | zeroTag | amount | reserve | ok
  deriving DecidableEq

structure Body where
  to : Nat
  value : Nat
  wire : Wire
  deriving DecidableEq

def body (d : Deposit) : Body := ⟨d.entry, d.value, d.payload⟩

end Ghost.CommitBody
