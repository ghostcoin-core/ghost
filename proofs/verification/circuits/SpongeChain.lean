/- Keccak-256 multi-block sponge chaining and padding soundness.

   Proves that:
   1. First-block zero-capacity AIR constraints compute `absorbBlock zeroLimbState block`.
   2. Continuation-block output-bit recomposition, bit-XOR absorption, and capacity-carry
      constraints compute `absorbBlock prevOut nextBlock`.
   3. Any `k`-block sponge chain (`k ≥ 1`) inside a KeccakAir-satisfying trace computes
      exact `spongeBlocks`, and when padded with `0x01 || 0* || 0x80` (`0x81`), squeezes
      exact `keccak256 msg`.
   4. Keccak `0x01..0x80` padding is injective on byte lists. -/
import KeccakRound

namespace Ghost.Circuits

abbrev BlockBytes := Nat → Nat
abbrev Digest32 := Nat → Nat

def validBlockBytes (b : BlockBytes) : Prop := ∀ i < rateBytes, b i < 256
def validDigest32 (d : Digest32) : Prop := ∀ i < 32, d i < 256

def zeroLimbState : LimbState := fun _ => 0

theorem zeroLimbState_valid : validLimbState zeroLimbState := by
  intro i _; simp [zeroLimbState]

def xorLimb (a b : Nat) : Nat :=
  packLimb (fun z => bitXor ((a / 2 ^ z) % 2) ((b / 2 ^ z) % 2))

theorem xorLimb_lt (a b : Nat) : xorLimb a b < 65536 :=
  packLimb_lt (fun z _ => bitXor_le_one (by omega) (by omega))

theorem xorLimb_zero_left {b : Nat} (hb : b < 65536) : xorLimb 0 b = b := by
  unfold xorLimb packLimb
  have hc : packBits (fun z => bitXor (0 / 2 ^ z % 2) (b / 2 ^ z % 2)) 16 =
      packBits (fun z => (b / 2 ^ z) % 2) 16 := by
    apply packBits_congr
    intro z _
    simp only [Nat.zero_div, Nat.zero_mod]
    exact bitXor_zero_left (by omega)
  rw [hc]
  exact packBits_extract_bit hb

def absorbBlock (st : LimbState) (b : BlockBytes) : LimbState :=
  fun j => if j < rateLimbs then xorLimb (st j) (pairLE (b (2 * j)) (b (2 * j + 1))) else st j

theorem absorbBlock_valid {st : LimbState} (hst : validLimbState st) (b : BlockBytes) :
    validLimbState (absorbBlock st b) := by
  intro j hj
  unfold absorbBlock
  split
  · exact xorLimb_lt _ _
  · exact hst j hj

theorem absorbBlock_congr {st₁ st₂ : LimbState} {b₁ b₂ : BlockBytes}
    (hs : ∀ j < 100, st₁ j = st₂ j)
    (hb : ∀ i < rateBytes, b₁ i = b₂ i) :
    ∀ j < 100, absorbBlock st₁ b₁ j = absorbBlock st₂ b₂ j := by
  intro j hj
  unfold absorbBlock
  split
  next hjr =>
    unfold rateLimbs rateBytes at *
    rw [hs j hj, hb (2 * j) (by omega), hb (2 * j + 1) (by omega)]
  next _ =>
    exact hs j hj

theorem absorbBlock_zero {b : BlockBytes} (hb : validBlockBytes b) :
    ∀ j < 100, absorbBlock zeroLimbState b j =
      if j < rateLimbs then pairLE (b (2 * j)) (b (2 * j + 1)) else 0 := by
  intro j hj
  unfold absorbBlock zeroLimbState
  split
  next hjr =>
    unfold rateLimbs at hjr
    have h1 := hb (2 * j) (by unfold rateBytes; omega)
    have h2 := hb (2 * j + 1) (by unfold rateBytes; omega)
    exact xorLimb_zero_left (by unfold pairLE; omega)
  next _ => rfl

def spongeBlocks (st : LimbState) : List BlockBytes → LimbState
  | [] => st
  | b :: rest => spongeBlocks (keccakFLimbs (absorbBlock st b)) rest

theorem spongeBlocks_valid {st : LimbState} (hst : validLimbState st) (bs : List BlockBytes) :
    validLimbState (spongeBlocks st bs) := by
  induction bs generalizing st with
  | nil => exact hst
  | cons b rest ih => exact ih (keccakFLimbs_valid _)

theorem spongeBlocks_congr {st₁ st₂ : LimbState} {bs₁ bs₂ : List BlockBytes}
    (hs : ∀ j < 100, st₁ j = st₂ j)
    (hlen : bs₁.length = bs₂.length)
    (hb : ∀ (k : Nat) (hk1 : k < bs₁.length) (hk2 : k < bs₂.length),
      ∀ i < rateBytes, (bs₁[k]'hk1) i = (bs₂[k]'hk2) i) :
    ∀ j < 100, spongeBlocks st₁ bs₁ j = spongeBlocks st₂ bs₂ j := by
  induction bs₁ generalizing st₁ st₂ bs₂ with
  | nil =>
    cases bs₂ with
    | nil => exact hs
    | cons _ _ => simp at hlen
  | cons b₁ r₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ r₂ =>
      simp only [List.length_cons] at hlen
      have h0 : ∀ i < rateBytes, b₁ i = b₂ i :=
        hb 0 (by simp) (by simp)
      have hnext : ∀ j < 100,
          keccakFLimbs (absorbBlock st₁ b₁) j = keccakFLimbs (absorbBlock st₂ b₂) j :=
        keccakFLimbs_congr (absorbBlock_congr hs h0)
      exact ih (st₂ := keccakFLimbs (absorbBlock st₂ b₂)) (bs₂ := r₂) hnext (by omega)
        (fun k hk1 hk2 i hi => hb (k + 1) (by simp; omega) (by simp; omega) i hi)

theorem spongeBlocks_append (st : LimbState) (bs : List BlockBytes) (b : BlockBytes) :
    ∀ j < 100, spongeBlocks st (bs ++ [b]) j = keccakFLimbs (absorbBlock (spongeBlocks st bs) b) j := by
  induction bs generalizing st with
  | nil => intro j _; rfl
  | cons x rest ih => exact ih (keccakFLimbs (absorbBlock st x))

def squeezeDigest (st : LimbState) : Digest32 :=
  fun i => if i < 32 then (st (i / 2) / (if i % 2 = 0 then 1 else 256)) % 256 else 0

theorem squeezeDigest_valid (st : LimbState) : validDigest32 (squeezeDigest st) := by
  intro i hi
  unfold squeezeDigest
  simp only [hi, ↓reduceIte]
  exact Nat.mod_lt _ (by decide)

theorem squeezeDigest_congr {st₁ st₂ : LimbState} (h : ∀ j < 16, st₁ j = st₂ j) :
    ∀ i < 32, squeezeDigest st₁ i = squeezeDigest st₂ i := by
  intro i hi
  unfold squeezeDigest
  simp only [hi, ↓reduceIte]
  rw [h (i / 2) (by omega)]

theorem pairLE_squeezeDigest {st : LimbState} (hst : validLimbState st) {j : Nat} (hj : j < 16) :
    pairLE (squeezeDigest st (2 * j)) (squeezeDigest st (2 * j + 1)) = st j := by
  unfold pairLE squeezeDigest
  have h1 : 2 * j < 32 := by omega
  have h2 : 2 * j + 1 < 32 := by omega
  have h3 : (2 * j) / 2 = j := by omega
  have h4 : (2 * j + 1) / 2 = j := by omega
  have h5 : (2 * j) % 2 = 0 := by omega
  have h6 : (2 * j + 1) % 2 ≠ 0 := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Nat.div_one]
  have hlt := hst j (by omega)
  omega

-- Original Keccak-256 padding: `0x01 || 0* || 0x80` (or `0x81` when 1 byte remains).
def numPadBlocks (len : Nat) : Nat := len / rateBytes + 1

def padByteAt (msg : List Nat) (idx : Nat) : Nat :=
  let total := numPadBlocks msg.length * rateBytes
  if h : idx < msg.length then
    msg[idx]'h
  else if idx = msg.length ∧ idx + 1 = total then
    0x81
  else if idx = msg.length then
    0x01
  else if idx + 1 = total then
    0x80
  else
    0

def keccakPadBlocks (msg : List Nat) : List BlockBytes :=
  (List.range (numPadBlocks msg.length)).map (fun n i => padByteAt msg (n * rateBytes + i))

def keccak256 (msg : List Nat) : Digest32 :=
  squeezeDigest (spongeBlocks zeroLimbState (keccakPadBlocks msg))

def taggedHash (tag msg : List Nat) : Digest32 :=
  keccak256 (tag ++ msg)

theorem padByteAt_lt (msg : List Nat) (hmsg : ∀ x ∈ msg, x < 256) (idx : Nat) :
    padByteAt msg idx < 256 := by
  unfold padByteAt
  dsimp only []
  split
  next h => exact hmsg _ (List.getElem_mem h)
  · split
    · decide
    · split
      · decide
      · split <;> decide

theorem keccak256_valid (msg : List Nat) : validDigest32 (keccak256 msg) :=
  squeezeDigest_valid _

-- Padding injectivity: equal padded block counts and bytes imply equal messages.
theorem keccakPad_injective {m₁ m₂ : List Nat}
    (hblocks : numPadBlocks m₁.length = numPadBlocks m₂.length)
    (hbytes : ∀ idx < numPadBlocks m₁.length * rateBytes, padByteAt m₁ idx = padByteAt m₂ idx) :
    m₁ = m₂ := by
  have hlen_eq : m₁.length = m₂.length := by
    apply Classical.byContradiction
    intro hne
    have hlt_or : m₁.length < m₂.length ∨ m₂.length < m₁.length := by omega
    have htot1 : m₁.length < numPadBlocks m₁.length * rateBytes := by
      unfold numPadBlocks rateBytes; omega
    have htot2 : m₂.length < numPadBlocks m₂.length * rateBytes := by
      unfold numPadBlocks rateBytes; omega
    have hcase : ∀ (a b : List Nat),
        numPadBlocks a.length = numPadBlocks b.length →
        (∀ idx < numPadBlocks a.length * rateBytes, padByteAt a idx = padByteAt b idx) →
        a.length < b.length → False := by
      intro a b hb hby hlt
      have htot_eq : numPadBlocks a.length * rateBytes = numPadBlocks b.length * rateBytes := by rw [hb]
      have htot_a : a.length < numPadBlocks a.length * rateBytes := by unfold numPadBlocks rateBytes; omega
      have htot_b : b.length < numPadBlocks b.length * rateBytes := by unfold numPadBlocks rateBytes; omega
      have hlast_idx : numPadBlocks a.length * rateBytes - 1 < numPadBlocks a.length * rateBytes := by
        unfold numPadBlocks rateBytes; omega
      have hlast := hby (numPadBlocks a.length * rateBytes - 1) hlast_idx
      by_cases hbend : b.length + 1 = numPadBlocks b.length * rateBytes
      · have ha_val : padByteAt a (numPadBlocks a.length * rateBytes - 1) = 0x80 := by
          unfold padByteAt; dsimp only []
          have h1 : ¬(numPadBlocks a.length * rateBytes - 1 < a.length) := by omega
          have h2 : ¬(numPadBlocks a.length * rateBytes - 1 = a.length) := by omega
          have h3 : numPadBlocks a.length * rateBytes - 1 + 1 = numPadBlocks a.length * rateBytes := by omega
          simp [h1, h2, h3]
        have hb_val : padByteAt b (numPadBlocks a.length * rateBytes - 1) = 0x81 := by
          unfold padByteAt; dsimp only []
          rw [htot_eq]
          have h2 : numPadBlocks b.length * rateBytes - 1 = b.length := by omega
          rw [h2]
          simp [hbend]
        rw [ha_val, hb_val] at hlast
        omega
      · have hb_idx : b.length < numPadBlocks a.length * rateBytes := by omega
        have heq := hby b.length hb_idx
        have ha_val : padByteAt a b.length = 0 := by
          unfold padByteAt; dsimp only []
          have h1 : ¬(b.length < a.length) := by omega
          have h2 : ¬(b.length = a.length) := by omega
          have h3 : ¬(b.length + 1 = numPadBlocks a.length * rateBytes) := by omega
          simp [h1, h2, h3]
        have hb_val : padByteAt b b.length = 0x01 := by
          unfold padByteAt; dsimp only []
          simp [hbend]
        rw [ha_val, hb_val] at heq
        omega
    rcases hlt_or with h1 | h2
    · exact hcase m₁ m₂ hblocks hbytes h1
    · exact hcase m₂ m₁ hblocks.symm (fun idx hi => (hbytes idx (by rw [hblocks]; exact hi)).symm) h2
  apply List.ext_getElem hlen_eq
  intro i hi1 hi2
  have hi_pad : i < numPadBlocks m₁.length * rateBytes := by unfold numPadBlocks rateBytes; omega
  have heq := hbytes i hi_pad
  unfold padByteAt at heq
  simpa [hi1, hi2] using heq

-- Trace accessors for `BITS` (1088 bits = 136 bytes) and `DIR`.
def blockBit (t : Trace) (r z : Nat) : Nat := t r (bitsBase + z)
def blockByte (t : Trace) (r i : Nat) : Nat := packByte (fun z => blockBit t r (8 * i + z))
def blockLimb (t : Trace) (r j : Nat) : Nat := pairLE (blockByte t r (2 * j)) (blockByte t r (2 * j + 1))
def dirBit (t : Trace) (r : Nat) : Nat := t r dirCol

structure BitsDirSat (H : Nat) (t : Trace) : Prop where
  canonical : ∀ r < H, ∀ z < numBits, blockBit t r z < modulus
  dirCanonical : ∀ r < H, dirBit t r < modulus
  bitsBool : ∀ r < H, ∀ z < numBits, isBit (blockBit t r z)
  dirBool : ∀ r < H, isBit (dirBit t r)

theorem blockBit_le_one {H : Nat} {t : Trace} (hb : BitsDirSat H t) {r z : Nat}
    (hr : r < H) (hz : z < numBits) : blockBit t r z ≤ 1 := by
  rcases asBit (hb.canonical r hr z hz) (hb.bitsBool r hr z hz) with e | e <;> omega

theorem dirBit_le_one {H : Nat} {t : Trace} (hb : BitsDirSat H t) {r : Nat} (hr : r < H) :
    dirBit t r ≤ 1 := by
  rcases asBit (hb.dirCanonical r hr) (hb.dirBool r hr) with e | e <;> omega

theorem blockByte_lt {H : Nat} {t : Trace} (hb : BitsDirSat H t) {r i : Nat}
    (hr : r < H) (hi : i < rateBytes) : blockByte t r i < 256 := by
  unfold blockByte
  exact packByte_lt (fun z hz => blockBit_le_one hb hr (by unfold numBits rateBytes at *; omega))

theorem blockLimb_eq_packLimb (t : Trace) (r j : Nat) :
    blockLimb t r j = packLimb (fun z => blockBit t r (16 * j + z)) := by
  unfold blockLimb blockByte
  rw [packLimb_eq_pairLE]
  unfold pairLE packByte
  congr 1
  · apply packBits_congr; intro k _; rw [show 8 * (2 * j) + k = 16 * j + k by omega]
  · congr 1; apply packBits_congr; intro k _; rw [show 8 * (2 * j + 1) + k = 16 * j + (8 + k) by omega]

-- AIR constraints for first block and continuation block (from `air.rs` items 2 & 3).
structure FirstBlockSat (t : Trace) (p : Nat) : Prop where
  rate : ∀ j < rateLimbs, preLimb t (numRounds * p) j % modulus = blockLimb t (numRounds * p) j % modulus
  cap : ∀ j, rateLimbs ≤ j → j < stateLimbs → preLimb t (numRounds * p) j % modulus = 0

structure ContBlockSat (t : Trace) (p : Nat) : Prop where
  prevPos : 0 < p
  outBits : ∀ j < rateLimbs,
    outLimb t (numRounds * (p - 1) + 23) j % modulus =
      blockLimb t (numRounds * (p - 1) + 23) j % modulus
  xorRate : ∀ j < rateLimbs,
    preLimb t (numRounds * p) j % modulus =
      packLimb (fun z =>
        bitXor (blockBit t (numRounds * (p - 1) + 23) (16 * j + z))
               (blockBit t (numRounds * p) (16 * j + z))) % modulus
  capCarry : ∀ j, rateLimbs ≤ j → j < stateLimbs →
    preLimb t (numRounds * p) j % modulus = outLimb t (numRounds * (p - 1) + 23) j % modulus

-- Theorem 1: First-block zero-capacity AIR soundness.
theorem firstBlock_sound {H : Nat} {t : Trace}
    (hk : KeccakAirSat H t) (hb : BitsDirSat H t) {p : Nat}
    (hp : numRounds * (p + 1) ≤ H) (hf : FirstBlockSat t p) :
    ∀ j < 100, preLimb t (numRounds * p) j =
      absorbBlock zeroLimbState (blockByte t (numRounds * p)) j := by
  have hr : numRounds * p < H := by unfold numRounds at *; omega
  have hvalid_b : validBlockBytes (blockByte t (numRounds * p)) :=
    fun i hi => blockByte_lt hb hr hi
  intro j hj
  rw [absorbBlock_zero hvalid_b j hj]
  have hpre_lt : preLimb t (numRounds * p) j < modulus :=
    hk.canonical (numRounds * p) hr (preimageBase + j) (by unfold preimageBase numKeccakCols; omega)
  by_cases hjr : j < rateLimbs
  · simp only [hjr, ↓reduceIte]
    have heq := hf.rate j hjr
    have hbl_lt : blockLimb t (numRounds * p) j < modulus := by
      unfold blockLimb pairLE
      have h1 := hvalid_b (2 * j) (by unfold rateLimbs rateBytes at *; omega)
      have h2 := hvalid_b (2 * j + 1) (by unfold rateLimbs rateBytes at *; omega)
      unfold modulus; omega
    exact mod_eq_of_lt_modulus hpre_lt hbl_lt heq
  · simp only [hjr, ↓reduceIte]
    have heq := hf.cap j (by omega) (by unfold stateLimbs; omega)
    rwa [Nat.mod_eq_of_lt hpre_lt] at heq

-- Theorem 2: Continuation-block bit-XOR + capacity carry AIR soundness.
theorem contBlock_sound {H : Nat} {t : Trace}
    (hk : KeccakAirSat H t) (hb : BitsDirSat H t) {p : Nat}
    (hp : numRounds * (p + 1) ≤ H) (hc : ContBlockSat t p) :
    ∀ j < 100, preLimb t (numRounds * p) j =
      absorbBlock (outLimb t (numRounds * (p - 1) + 23)) (blockByte t (numRounds * p)) j := by
  have hp_pos := hc.prevPos
  have hr_prev : numRounds * (p - 1) + 23 < H := by unfold numRounds at *; omega
  have hr_cur : numRounds * p < H := by unfold numRounds at *; omega
  have hprev_valid : validLimbState (outLimb t (numRounds * (p - 1) + 23)) := by
    have hblk := (keccakBlock_sound hk (p := p - 1) (by unfold numRounds at *; omega)).2.2
    intro i hi
    rw [hblk i hi]
    exact keccakFLimbs_valid _ i hi
  intro j hj
  unfold absorbBlock
  have hpre_lt : preLimb t (numRounds * p) j < modulus :=
    hk.canonical (numRounds * p) hr_cur (preimageBase + j) (by unfold preimageBase numKeccakCols; omega)
  by_cases hjr : j < rateLimbs
  · simp only [hjr, ↓reduceIte]
    have hprev_out_lt : outLimb t (numRounds * (p - 1) + 23) j < 65536 := hprev_valid j hj
    -- Step A: `blockBit (last_row (p - 1)) (16*j + z)` equals bit `z` of `outLimb (last_row (p - 1)) j`!
    have hprev_bits : ∀ z < 16,
        blockBit t (numRounds * (p - 1) + 23) (16 * j + z) =
          (outLimb t (numRounds * (p - 1) + 23) j / 2 ^ z) % 2 := by
      have hout_eq := hc.outBits j hjr
      rw [blockLimb_eq_packLimb] at hout_eq
      have hdecomp : outLimb t (numRounds * (p - 1) + 23) j =
          packLimb (fun z => (outLimb t (numRounds * (p - 1) + 23) j / 2 ^ z) % 2) :=
        (packBits_extract_bit (n := 16) hprev_out_lt).symm
      rw [hdecomp] at hout_eq
      have hinj := packBits_mod_inj (n := 16) (by unfold modulus; decide)
        (fun z _ => by omega)
        (fun z hz => blockBit_le_one hb hr_prev (by unfold numBits rateLimbs at *; omega))
        hout_eq
      intro z hz
      exact (hinj z hz).symm
    -- Step B: `blockBit (first_row p) (16*j + z)` equals bit `z` of `pairLE (blockByte (2j)) (blockByte (2j+1))`!
    have hcur_bits : ∀ z < 16,
        blockBit t (numRounds * p) (16 * j + z) =
          (pairLE (blockByte t (numRounds * p) (2 * j)) (blockByte t (numRounds * p) (2 * j + 1)) / 2 ^ z) % 2 := by
      intro z hz
      change blockBit t (numRounds * p) (16 * j + z) = (blockLimb t (numRounds * p) j / 2 ^ z) % 2
      rw [blockLimb_eq_packLimb]
      exact (packBits_bit (fun k hk => blockBit_le_one hb hr_cur (by unfold numBits rateLimbs at *; omega)) hz).symm
    -- Step C: `xorRate` gives exact `xorLimb`!
    have hxor := hc.xorRate j hjr
    have hpack_eq : packLimb (fun z =>
          bitXor (blockBit t (numRounds * (p - 1) + 23) (16 * j + z))
                 (blockBit t (numRounds * p) (16 * j + z))) =
        xorLimb (outLimb t (numRounds * (p - 1) + 23) j)
                (pairLE (blockByte t (numRounds * p) (2 * j)) (blockByte t (numRounds * p) (2 * j + 1))) := by
      unfold xorLimb packLimb
      apply packBits_congr
      intro z hz
      rw [hprev_bits z hz, hcur_bits z hz]
    rw [hpack_eq] at hxor
    have hxor_lt : xorLimb (outLimb t (numRounds * (p - 1) + 23) j)
        (pairLE (blockByte t (numRounds * p) (2 * j)) (blockByte t (numRounds * p) (2 * j + 1))) < modulus := by
      have := xorLimb_lt (outLimb t (numRounds * (p - 1) + 23) j)
        (pairLE (blockByte t (numRounds * p) (2 * j)) (blockByte t (numRounds * p) (2 * j + 1)))
      unfold modulus; omega
    exact mod_eq_of_lt_modulus hpre_lt hxor_lt hxor
  · simp only [hjr, ↓reduceIte]
    have hcap := hc.capCarry j (by omega) (by unfold stateLimbs; omega)
    have hout_lt : outLimb t (numRounds * (p - 1) + 23) j < modulus := by
      have := hprev_valid j hj; unfold modulus; omega
    exact mod_eq_of_lt_modulus hpre_lt hout_lt hcap

-- Theorem 3: Multi-block sponge chaining soundness (`k ≥ 1` consecutive permutations).
theorem spongeChain_sound {H : Nat} {t : Trace}
    (hk : KeccakAirSat H t) (hb : BitsDirSat H t)
    {start k : Nat} (hk_pos : 0 < k) (hfit : numRounds * (start + k) ≤ H)
    (hfirst : FirstBlockSat t start)
    (hcont : ∀ n, 1 ≤ n → n < k → ContBlockSat t (start + n)) :
    ∀ j < 100,
      outLimb t (numRounds * (start + k - 1) + 23) j =
        spongeBlocks zeroLimbState
          ((List.range k).map (fun n => blockByte t (numRounds * (start + n)))) j := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro j hj
      have hblk := (keccakBlock_sound hk (p := start) (by unfold numRounds at *; omega)).2.2 j hj
      have hpre := firstBlock_sound hk hb (p := start) (by unfold numRounds at *; omega) hfirst
      simp only [Nat.add_sub_cancel, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
                 List.map_nil, spongeBlocks, Nat.add_zero]
      rw [hblk]
      exact keccakFLimbs_congr hpre j hj
    | succ m =>
      have hprev := ih (by omega) (by unfold numRounds at *; omega)
        (fun n h1 h2 => hcont n h1 (by omega))
      have hc_last := hcont (m + 1) (by omega) (by omega)
      have hpre_last := contBlock_sound hk hb (p := start + (m + 1))
        (by unfold numRounds at *; omega) hc_last
      have hblk_last := (keccakBlock_sound hk (p := start + (m + 1))
        (by unfold numRounds at *; omega)).2.2
      intro j hj
      have hlist : (List.range (m + 2)).map (fun n => blockByte t (numRounds * (start + n))) =
          (List.range (m + 1)).map (fun n => blockByte t (numRounds * (start + n))) ++
          [blockByte t (numRounds * (start + (m + 1)))] := by
        rw [List.range_succ, List.map_append]; rfl
      rw [hlist, spongeBlocks_append _ _ _ j hj]
      have hsub1 : start + (m + 1) - 1 = start + m := by omega
      have hsub2 : start + (m + 2) - 1 = start + (m + 1) := by omega
      rw [hsub2, hblk_last j hj]
      apply keccakFLimbs_congr _ j hj
      intro idx hidx
      rw [hpre_last idx hidx, hsub1]
      exact absorbBlock_congr hprev (fun _ _ => rfl) idx hidx

-- Theorem 4: Padded Keccak-256 hash soundness for any scheduled multi-block hash.
theorem paddedHash_sound {H : Nat} {t : Trace}
    (hk : KeccakAirSat H t) (hb : BitsDirSat H t)
    {start : Nat} {msg : List Nat}
    (hfit : numRounds * (start + numPadBlocks msg.length) ≤ H)
    (hfirst : FirstBlockSat t start)
    (hcont : ∀ n, 1 ≤ n → n < numPadBlocks msg.length → ContBlockSat t (start + n))
    (hblocks : ∀ n < numPadBlocks msg.length, ∀ i < rateBytes,
      blockByte t (numRounds * (start + n)) i = padByteAt msg (n * rateBytes + i)) :
    (∀ i < 32, squeezeDigest (outLimb t (numRounds * (start + numPadBlocks msg.length - 1) + 23)) i = keccak256 msg i) ∧
    (∀ j < 16, outLimb t (numRounds * (start + numPadBlocks msg.length - 1) + 23) j =
      pairLE (keccak256 msg (2 * j)) (keccak256 msg (2 * j + 1))) := by
  have hk_pos : 0 < numPadBlocks msg.length := Nat.succ_pos _
  have hsp := spongeChain_sound hk hb hk_pos hfit hfirst hcont
  have hcongr : ∀ j < 100,
      spongeBlocks zeroLimbState
        ((List.range (numPadBlocks msg.length)).map (fun n => blockByte t (numRounds * (start + n)))) j =
      spongeBlocks zeroLimbState (keccakPadBlocks msg) j := by
    apply spongeBlocks_congr (fun _ _ => rfl)
    · simp [keccakPadBlocks]
    · intro k hk1 hk2 i hi
      simp only [List.length_map, List.length_range] at hk1
      simp only [keccakPadBlocks, List.getElem_map, List.getElem_range]
      exact hblocks k hk1 i hi
  have hout_eq : ∀ j < 100,
      outLimb t (numRounds * (start + numPadBlocks msg.length - 1) + 23) j =
      spongeBlocks zeroLimbState (keccakPadBlocks msg) j :=
    fun j hj => (hsp j hj).trans (hcongr j hj)
  have hst_valid : validLimbState (spongeBlocks zeroLimbState (keccakPadBlocks msg)) :=
    spongeBlocks_valid zeroLimbState_valid _
  constructor
  · intro i hi
    unfold keccak256
    exact squeezeDigest_congr (fun j hj => hout_eq j (by omega)) i hi
  · intro j hj
    rw [hout_eq j (by omega)]
    unfold keccak256
    exact (pairLE_squeezeDigest hst_valid hj).symm

end Ghost.Circuits

#print axioms Ghost.Circuits.absorbBlock_zero
#print axioms Ghost.Circuits.keccakPad_injective
#print axioms Ghost.Circuits.firstBlock_sound
#print axioms Ghost.Circuits.contBlock_sound
#print axioms Ghost.Circuits.spongeChain_sound
#print axioms Ghost.Circuits.paddedHash_sound
