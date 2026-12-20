import OpeningLayout
import Conservation
import SpendOnce

/- The input and marker are read at separate rows of the evaluator.
   K is any deterministic digest function. Its cryptographic properties
   are independent of the equalities in this file. -/

namespace Ghost.Opening

abbrev Bytes (n : Nat) := Fin n → Nat
abbrev Digest := Fin 32 → Fin 256
abbrev Hash := List Nat → Digest

def digestNat (d : Digest) (i : Nat) : Nat :=
  if h : i < 32 then (d ⟨i, h⟩).val else 0

def word (d : Digest) : Spend.Word := BitVec.ofNat 256 (amount (digestNat d))

def pairLE (xs : Word) (j : Fin 16) : Nat :=
  xs (2 * j.val) + 256 * xs (2 * j.val + 1)

def firstRow (start i : Nat) : Nat := start + (i / blockBytes) * rounds

-- The bit numbering is little endian inside each byte. Work with the
-- canonical field value. No secret is taken from the honest prover.
def readBlock (t : Trace) (start i : Nat) : Nat :=
  octet (fun b => t (firstRow start i) (blockBase + 8 * (i % blockBytes) + b)) % modulus

-- s, r, b, salt, type, content fingerprint (zero for coins), rule.
def fingerprint (p : Plan) (t : Trace) : Bytes 178 :=
  fun i => readBlock t p.fingerprintRow (p.fingerprintStart + i.val)

def key (body : Bytes 178) : Bytes 80 :=
  fun i => body ⟨32 + i.val, by omega⟩

def markerBytes (p : Plan) (t : Trace) : Bytes 80 :=
  fun i => readBlock t p.markerRow (p.markerStart + i.val)

def digestRow (p : Plan) (t : Trace) (j : Fin 16) : Nat :=
  t (p.markerRow + rounds - 1) (digestCols[j.val]?.getD 0) % modulus

def markerOf (K : Hash) (p : Plan) (body : Bytes 178) : Digest :=
  K (p.markerTag ++ List.ofFn (key body))

-- Projected equality constraints. Each byte source and its selector
-- and every one of the 80 transitions are checked against the evaluator.
structure Carries (p : Plan) (t : Trace) : Prop where
  stable : ∀ r, r + 1 < p.height → ∀ i : Fin 80,
    t (r + 1) (carryBase + i.val) % modulus = t r (carryBase + i.val) % modulus
  input : ∀ i : Fin 80, key (fingerprint p t) i =
    t (firstRow p.fingerprintRow (p.fingerprintStart + (32 + i.val))) (carryBase + i.val) % modulus
  marker : ∀ i : Fin 80, markerBytes p t i =
    t (firstRow p.markerRow (p.markerStart + i.val)) (carryBase + i.val) % modulus

def Fits (p : Plan) : Prop :=
  (∀ i : Fin 80, firstRow p.fingerprintRow (p.fingerprintStart + (32 + i.val)) < p.height) ∧
  (∀ i : Fin 80, firstRow p.markerRow (p.markerStart + i.val) < p.height) ∧
  p.markerRow + rounds ≤ p.height ∧ digestCols.length = 16 ∧
  p.markerTag.length = p.markerStart ∧ p.markerStart + 80 < blockBytes

theorem coinFits : Fits coin := by unfold Fits; decide +kernel
theorem dataFits : Fits data := by unfold Fits; decide +kernel
theorem holdFits : Fits hold := by unfold Fits; decide +kernel

theorem sameBytes {p : Plan} {t : Trace} (ok : Fits p) (eqs : Carries p t) :
    markerBytes p t = key (fingerprint p t) := by
  funext i
  have across (r : Nat) (bound : r < p.height) :
      t r (carryBase + i.val) % modulus = t 0 (carryBase + i.val) % modulus := by
    induction r with
    | zero => rfl
    | succ r ih => exact (eqs.stable r bound i).trans (ih (by omega))
  rw [eqs.marker i, eqs.input i, across _ (ok.2.1 i), across _ (ok.1 i)]

-- The hash assumption covers the evaluated permutation over the actual
-- tagged block with the checked framing. It says nothing about the input
-- opening, which is read out of a different part of the trace.
def Evaluated (K : Hash) (p : Plan) (t : Trace) : Prop :=
  ∀ j, digestRow p t j =
    pairLE (digestNat (K (p.markerTag ++ List.ofFn (markerBytes p t)))) j

theorem sameDigest {K p t} (ok : Fits p) (c : Carries p t) (hash : Evaluated K p t) :
    ∀ j, digestRow p t j = pairLE (digestNat (markerOf K p (fingerprint p t))) j := by
  unfold Evaluated at hash
  rw [sameBytes ok c] at hash
  exact hash

def Bytes32 (xs : Word) : Prop := ∀ i < 32, xs i < 256

theorem digestBound (d : Digest) : Bytes32 (digestNat d) := by
  intro i h
  simp only [digestNat, dif_pos h]
  exact Fin.isLt _

theorem unpack {x y : Word} (bx : Bytes32 x) (by' : Bytes32 y)
    (h : ∀ j, pairLE x j % modulus = pairLE y j) :
    ∀ i < 32, x i = y i := by
  intro i hi
  let j : Fin 16 := ⟨i / 2, by omega⟩
  have pos : j.val = i / 2 := rfl
  have x0 := bx (2*j.val) (by omega)
  have x1 := bx (2*j.val+1) (by omega)
  have y0 := by' (2*j.val) (by omega)
  have y1 := by' (2*j.val+1) (by omega)
  have eq := h j
  unfold pairLE modulus at eq
  rw [Nat.mod_eq_of_lt (by omega)] at eq
  rcases (show i = 2*j.val ∨ i = 2*j.val+1 by omega) with ev | od
  · rw [ev]; omega
  · rw [od]; omega

theorem readEqual {x y : Word} (n : Nat) (h : ∀ i < n, x i = y i) :
    readBE x n = readBE y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readBE, readBE, ih (fun i lo => h i (by omega)), h n (by omega)]

-- Public destination of the marker digest. A holding trace has no
-- public marker and therefore cannot establish a spend this way.
structure PublishedMarker (K : Hash) (p : Plan) (t : Trace) (pv : Word) (dst : Nat) : Prop where
  carries : Carries p t
  evaluated : Evaluated K p t
  destination : p.markerOutput = some dst
  bytes : Bytes32 (published pv dst)
  output : ∀ j, pairLE (published pv dst) j % modulus = digestRow p t j

theorem verifiedMarker {K p t pv dst} (ok : Fits p) (h : PublishedMarker K p t pv dst) :
    ∀ i < 32, pv (dst + i) = digestNat (markerOf K p (fingerprint p t)) i :=
  unpack h.bytes (digestBound _) (fun j =>
    (h.output j).trans (sameDigest ok h.carries h.evaluated j))

theorem privateHold (K : Hash) (t : Trace) (pv : Word) (dst : Nat) :
    ¬ PublishedMarker K hold t pv dst := by
  intro h
  cases h.destination

end Ghost.Opening
#print axioms Ghost.Opening.sameBytes
#print axioms Ghost.Opening.sameDigest
#print axioms Ghost.Opening.verifiedMarker
#print axioms Ghost.Opening.privateHold
