/- Full-height trace bridge (`H = 2^k`, e.g., 2,048 rows) connecting all 7 exported
   `StatementSpec` schedules to `KeccakAirSat`, `SpongeChain`, carried witness invariance,
   filler/tail row isolation, wraparound non-interference, and generic Merkle path extraction. -/
import SpongeChain
import ScheduleSpecs

namespace Ghost.Circuits

def firstRow (p : Nat) : Nat := numRounds * p
def lastRow (p : Nat) : Nat := numRounds * p + 23

-- Exact byte extraction from a 32-byte digest into a list of 32 bytes.
def bytesList (f : Nat → Nat) (n : Nat) : List Nat :=
  (List.range n).map f

theorem bytesList_length (f : Nat → Nat) (n : Nat) : (bytesList f n).length = n := by
  simp [bytesList]

theorem bytesList_getElem (f : Nat → Nat) (n i : Nat) (hi : i < n) :
    (bytesList f n)[i]'(by simp [bytesList, hi]) = f i := by
  simp [bytesList]

theorem bytesList_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    bytesList f n = bytesList g n := by
  apply List.ext_getElem (by simp [bytesList])
  intro i hi _
  simp only [bytesList, List.length_map, List.length_range] at hi
  simp only [bytesList, List.getElem_map, List.getElem_range]
  exact h i hi

def sliceBytes (f : Nat → Nat) (off n : Nat) : List Nat :=
  bytesList (fun i => f (off + i)) n

-- 1. Full-height partition verification across ALL 7 statements.
def validGeometryPartition (g : StatementGeometry) : Prop :=
  numRounds * (g.numPerms + g.fillerPerms) + g.tailRows = g.height ∧
  g.tailRows < numRounds ∧
  numRounds * g.numPerms ≤ g.height ∧
  g.height > 0

theorem all7_geometry_partitions :
    validGeometryPartition coinRevealV1Geometry ∧
    validGeometryPartition coinRevealV2Geometry ∧
    validGeometryPartition dataRevealGeometry ∧
    validGeometryPartition dataHoldGeometry ∧
    validGeometryPartition policyRevealGeometry ∧
    validGeometryPartition knowActionGeometry ∧
    validGeometryPartition knowPreimageGeometry := by
  unfold validGeometryPartition; decide

-- Explicitly verify CoinRevealV2: 47 scheduled + 38 filler + 8 tail = 2,048 rows.
theorem coinRevealV2_partition_exact :
    coinRevealV2Geometry.numPerms = 47 ∧
    coinRevealV2Geometry.fillerPerms = 38 ∧
    coinRevealV2Geometry.tailRows = 8 ∧
    numRounds * (47 + 38) + 8 = 2048 := by
  decide

-- Explicitly verify DataHold: 79 scheduled + 6 filler + 8 tail = 2,048 rows.
theorem dataHold_partition_exact :
    dataHoldGeometry.numPerms = 79 ∧
    dataHoldGeometry.fillerPerms = 6 ∧
    dataHoldGeometry.tailRows = 8 ∧
    numRounds * (79 + 6) + 8 = 2048 := by
  decide

-- 2. Wraparound impossibility theorem:
-- On any trace height `H` not divisible by 24 (including EVERY power of 2 such as
-- 256, 1024, 2048), enabling the cyclic transition constraint across row `H - 1 → 0`
-- contradicts `stepFlag 0 0 = 1`.
theorem wraparound_breaks_stepFlags {H : Nat} {t : Trace}
    (hH : 0 < H) (hndiv : H % numRounds ≠ 0) (hk : KeccakAirSat H t) :
    stepFlag t (H - 1) 23 ≠ stepFlag t 0 0 := by
  have h0 := hk.flagFirst0 hH
  have hlast := stepFlags_exact hk (H - 1) (by omega) 23 (by decide)
  have hne : 23 ≠ (H - 1) % numRounds := by
    unfold numRounds at *; omega
  rw [h0, hlast, if_neg hne]
  decide

-- Specific power-of-two height wraparound theorems.
theorem height2048_not_div24 : 2048 % numRounds ≠ 0 := by decide
theorem height1024_not_div24 : 1024 % numRounds ≠ 0 := by decide
theorem height256_not_div24 : 256 % numRounds ≠ 0 := by decide

-- 3. Full StatementAir trace satisfaction predicate, matching every constraint category
-- checked 1-to-1 against Plonky3's `get_symbolic_constraints` in `project_circuits.rs`.
def carryValOf (t : Trace) (base j : Nat) : Nat :=
  if j = 0 ∨ j = 6 then 0
  else t 0 (carryBase + base + 2 * (j - 1)) + 2 * t 0 (carryBase + base + 2 * (j - 1) + 1)

def permSrcAt (perm : PermSpec) (i : Nat) : ByteSrc :=
  (expandRuns perm.runs)[i]?.getD .free

structure FullTraceSat (spec : StatementSpec) (t : Trace) (pv : Nat → Nat) : Prop where
  pvBytes : ∀ k < spec.geometry.numPublic, pv k < 256
  carriedCanonical : ∀ r < spec.geometry.height, ∀ c < spec.geometry.carried,
    t r (carryBase + c) < modulus
  -- Category 1: Keccak-f[1600] 24-round AIR across full height H (scheduled + filler + tail)
  keccak : KeccakAirSat spec.geometry.height t
  -- Category 2: BITS (1088) and DIR (1) boolean on every row
  bitsDir : BitsDirSat spec.geometry.height t
  -- Categories 3 & 4: First-block zero-capacity & continuation bit-XOR + capacity carry
  firstOrCont : ∀ (p : Nat) (hp : p < spec.perms.length),
    if (spec.perms[p]'hp).first then FirstBlockSat t p else ContBlockSat t p
  -- Categories 5 & 6: Every PermSpec byte source (`const`, `pub`, `carried`, `gated`) & limb ties
  byteSources : ∀ (p : Nat) (hp : p < spec.perms.length) (i : Nat), i < rateBytes →
    match permSrcAt (spec.perms[p]'hp) i with
    | .const v => blockByte t (firstRow p) i = v
    | .pub k => blockByte t (firstRow p) i = pv k
    | .carried c => blockByte t (firstRow p) i % modulus = t (firstRow p) (carryBase + c) % modulus
    | .gated c g =>
        blockByte t (firstRow p) i % modulus =
          (t (firstRow p) (carryBase + g) * t (firstRow p) (carryBase + c)) % modulus
    | .free | .prev _ | .node _ => True
  limbTies : ∀ (p : Nat) (hp : p < spec.perms.length),
    ∀ tie ∈ (spec.perms[p]'hp).limbTies,
      (blockByte t (firstRow p) tie.hi * 256 + blockByte t (firstRow p) tie.lo) % modulus =
        t (firstRow p) (carryBase + tie.col) % modulus
  -- Category 7: Prev digest links
  prevLinks : ∀ (p : Nat) (hp : p < spec.perms.length) (atOff : Nat),
    (spec.perms[p]'hp).prevAt = some atOff →
    0 < p ∧ ∀ j < digestLimbs,
      outLimb t (lastRow (p - 1)) j % modulus =
        pairLE (blockByte t (firstRow p) (atOff + 2 * j))
               (blockByte t (firstRow p) (atOff + 2 * j + 1)) % modulus
  -- Category 8: Tree-node directional links
  nodeLinks : ∀ (p : Nat) (hp : p < spec.perms.length) (atOff : Nat),
    (spec.perms[p]'hp).nodeAt = some atOff →
    0 < p ∧ ∀ j < digestLimbs,
      let L := pairLE (blockByte t (firstRow p) (atOff + 2 * j))
                      (blockByte t (firstRow p) (atOff + 2 * j + 1))
      let R := pairLE (blockByte t (firstRow p) (atOff + 32 + 2 * j))
                      (blockByte t (firstRow p) (atOff + 32 + 2 * j + 1))
      outLimb t (lastRow (p - 1)) j % modulus =
        (if dirBit t (firstRow p) = 0 then L else R) % modulus
  -- Category 9: Public digest outputs
  pubOutputs : ∀ (p : Nat) (hp : p < spec.perms.length) (dst : Nat),
    (spec.perms[p]'hp).output = some dst →
    ∀ j < digestLimbs,
      outLimb t (lastRow p) j % modulus =
        pairLE (pv (dst + 2 * j)) (pv (dst + 2 * j + 1)) % modulus
  -- Category 10: Carried digest outputs (ungated or gated)
  carriedOutputs : ∀ (p : Nat) (hp : p < spec.perms.length) (co : CarriedOutSpec),
    (spec.perms[p]'hp).carriedOutput = some co →
    ∀ j < digestLimbs,
      let sel := match co.gate with
        | none => 1
        | some g => t (lastRow p) (carryBase + g)
      let cols := pairLE (t (lastRow p) (carryBase + co.col + 2 * j))
                         (t (lastRow p) (carryBase + co.col + 2 * j + 1))
      (sel * fSub (outLimb t (lastRow p) j) cols) % modulus = 0
  -- Category 11: Carried column stability across all transitions `r + 1 < H`
  carriedStable : ∀ r, r + 1 < spec.geometry.height → ∀ c < spec.geometry.carried,
    t (r + 1) (carryBase + c) = t r (carryBase + c)
  -- Category 12: Public constants on first row
  pubConsts : ∀ kv ∈ spec.publicConsts, pv kv.1 = kv.2
  -- Category 13: Zero-carried columns on first row
  zeroCarried : ∀ c ∈ spec.zeroCarried, t 0 (carryBase + c) = 0
  -- Category 14: Override switch (boolean + nonzero inverse)
  switchSat : ∀ sw, spec.switch = some sw →
    isBit (t 0 (carryBase + sw.bit)) ∧
    (t 0 (carryBase + sw.bit) *
      fSub (fMul (sumN (fun k => t 0 (carryBase + sw.nonzero + k)) sw.nonzeroLen)
                 (t 0 (carryBase + sw.inverse))) 1) % modulus = 0
  -- Category 15: 96-bit limb conservation
  conservationSat : ∀ cons, spec.conservation = some cons →
    (∀ j, 1 ≤ j → j < 6 →
      isBit (t 0 (carryBase + cons.carries + 2 * (j - 1))) ∧
      isBit (t 0 (carryBase + cons.carries + 2 * (j - 1) + 1)) ∧
      (t 0 (carryBase + cons.carries + 2 * (j - 1)) *
       t 0 (carryBase + cons.carries + 2 * (j - 1) + 1)) % modulus = 0) ∧
    (∀ j < 6,
      (amountLimb (fun i => pv (cons.out + i)) j +
       t 0 (carryBase + cons.remainder + j) +
       amountLimb (fun i => pv (cons.fee + i)) j +
       carryValOf t cons.carries j) % modulus =
      (t 0 (carryBase + cons.v + j) + 65536 * carryValOf t cons.carries (j + 1)) % modulus)
  -- Category 16: DataHold marker ordering witness on `lastRow ord.markerPerm`
  orderingSat : ∀ ord, spec.ordering = some ord →
    let mRow := lastRow ord.markerPerm
    let lRow := firstRow (ord.markerPerm + 1)
    let markerB := fun i => blockByte t mRow (ordMarkerBit / 8 + i)
    let lowDiffB := fun i => blockByte t mRow (ordLowDiffBit / 8 + i)
    let highDiffB := fun i => blockByte t mRow (ordHighDiffBit / 8 + i)
    let lowBor := fun i => if i < 32 then blockBit t mRow (ordLowBorrowBit + i) else 0
    let highBor := fun i => if i < 32 then blockBit t mRow (ordHighBorrowBit + i) else 0
    let valB := fun i => blockByte t lRow (ord.valueAt + i)
    let nextB := fun i => blockByte t lRow (ord.nextAt + i)
    let zeroN := blockBit t mRow ordZeroNextBit
    (∀ j < digestLimbs,
      outLimb t mRow j % modulus = pairLE (markerB (2 * j)) (markerB (2 * j + 1)) % modulus) ∧
    (∀ i < 32, (valB i + 256 * lowBor i) % modulus = (markerB i + lowBor (i + 1) + lowDiffB i) % modulus) ∧
    lowBor 0 = 1 ∧
    (∀ i < 32, (markerB i + 256 * highBor i) % modulus = (nextB i + highBor (i + 1) + highDiffB i) % modulus) ∧
    (zeroN * sumN nextB 32) % modulus = 0 ∧
    ((1 - zeroN) * (1 - highBor 0)) % modulus = 0

-- Core Bridge Theorem 1: Carried witness invariance across the entire trace height `H`.
theorem carried_invariant {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {r c : Nat}
    (hr : r < spec.geometry.height) (hc : c < spec.geometry.carried) :
    t r (carryBase + c) = t 0 (carryBase + c) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [h.carriedStable r hr c hc, ih (by omega)]

-- Core Bridge Theorem 2: Scheduled permutation extraction (unaffected by filler/tail rows).
theorem scheduled_perm_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p : Nat} (hp : numRounds * (p + 1) ≤ spec.geometry.height) :
    validLimbState (preLimb t (firstRow p)) ∧
    ∀ i < 100, outLimb t (lastRow p) i = keccakFLimbs (preLimb t (firstRow p)) i := by
  have hb := keccakBlock_sound h.keccak hp
  exact ⟨hb.1, hb.2.2⟩

-- Core Bridge Theorem 3: Scheduled multi-block hash extraction.
theorem scheduled_hash_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {start : Nat} {msg : List Nat}
    (hfit : numRounds * (start + numPadBlocks msg.length) ≤ spec.geometry.height)
    (hlen : start + numPadBlocks msg.length ≤ spec.perms.length)
    (hfirst : (spec.perms[start]'(by have := Nat.succ_pos (msg.length / rateBytes); unfold numPadBlocks at hlen; omega)).first = true)
    (hcont : ∀ n, 1 ≤ n → (hn : n < numPadBlocks msg.length) →
      (spec.perms[start + n]'(by omega)).first = false)
    (hblocks : ∀ n < numPadBlocks msg.length, ∀ i < rateBytes,
      blockByte t (firstRow (start + n)) i = padByteAt msg (n * rateBytes + i)) :
    (∀ i < 32, squeezeDigest (outLimb t (lastRow (start + numPadBlocks msg.length - 1))) i = keccak256 msg i) ∧
    (∀ j < 16, outLimb t (lastRow (start + numPadBlocks msg.length - 1)) j =
      pairLE (keccak256 msg (2 * j)) (keccak256 msg (2 * j + 1))) := by
  have hp_pos : 0 < numPadBlocks msg.length := Nat.succ_pos _
  have hf : FirstBlockSat t start := by
    have := h.firstOrCont start (by omega)
    simpa [hfirst] using this
  have hc : ∀ n, 1 ≤ n → n < numPadBlocks msg.length → ContBlockSat t (start + n) := by
    intro n h1 hn
    have := h.firstOrCont (start + n) (by omega)
    simpa [hcont n h1 hn] using this
  exact paddedHash_sound h.keccak h.bitsDir hfit hf hc hblocks

-- Core Bridge Theorem 4: Public output digest extraction (32 bytes exact).
theorem public_output_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p dst : Nat}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hdst_fit : dst + 32 ≤ spec.geometry.numPublic)
    (hout : (spec.perms[p]'hp).output = some dst) :
    ∀ i < 32, pv (dst + i) = squeezeDigest (outLimb t (lastRow p)) i := by
  have hblk := (keccakBlock_sound h.keccak hfit).2.2
  have hvalid : validLimbState (outLimb t (lastRow p)) := by
    intro j hj; rw [show lastRow p = numRounds * p + 23 from rfl, hblk j hj]; exact keccakFLimbs_valid _ j hj
  have hlinks := h.pubOutputs p hp dst hout
  intro i hi
  let j := i / 2
  have hj : j < 16 := by omega
  have heq := hlinks j hj
  rw [← pairLE_squeezeDigest hvalid hj] at heq
  have hpair := pairLE_inj
    (squeezeDigest_valid _ (2 * j) (by omega)) (squeezeDigest_valid _ (2 * j + 1) (by omega))
    (h.pvBytes (dst + 2 * j) (by omega)) (h.pvBytes (dst + 2 * j + 1) (by omega)) heq
  rcases (show i = 2 * j ∨ i = 2 * j + 1 by omega) with h0 | h1
  · rw [h0]; exact hpair.1.symm
  · rw [h1]; exact hpair.2.symm

-- Core Bridge Theorem 5: Prev link digest extraction (32 bytes exact).
theorem prev_link_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p atOff : Nat}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hat : atOff + 32 ≤ rateBytes)
    (hprev : (spec.perms[p]'hp).prevAt = some atOff) :
    0 < p ∧ ∀ i < 32,
      blockByte t (firstRow p) (atOff + i) = squeezeDigest (outLimb t (lastRow (p - 1))) i := by
  obtain ⟨hp_pos, hlinks⟩ := h.prevLinks p hp atOff hprev
  have hblk := (keccakBlock_sound h.keccak (p := p - 1) (by unfold numRounds at *; omega)).2.2
  have hvalid : validLimbState (outLimb t (lastRow (p - 1))) := by
    intro j hj; rw [show lastRow (p - 1) = numRounds * (p - 1) + 23 from rfl, hblk j hj]; exact keccakFLimbs_valid _ j hj
  have hr : firstRow p < spec.geometry.height := by unfold firstRow numRounds at *; omega
  refine ⟨hp_pos, ?_⟩
  intro i hi
  let j := i / 2
  have hj : j < 16 := by omega
  have heq := hlinks j hj
  rw [← pairLE_squeezeDigest hvalid hj] at heq
  have hpair := pairLE_inj
    (squeezeDigest_valid _ (2 * j) (by omega)) (squeezeDigest_valid _ (2 * j + 1) (by omega))
    (blockByte_lt h.bitsDir hr (by omega)) (blockByte_lt h.bitsDir hr (by omega)) heq
  rcases (show i = 2 * j ∨ i = 2 * j + 1 by omega) with h0 | h1
  · rw [h0]; exact hpair.1.symm
  · rw [h1]; exact hpair.2.symm

-- Core Bridge Theorem 6: Tree-node directional link extraction (32 bytes exact).
theorem node_link_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p atOff : Nat}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hat : atOff + 64 ≤ rateBytes)
    (hnode : (spec.perms[p]'hp).nodeAt = some atOff) :
    0 < p ∧
    (dirBit t (firstRow p) = 0 → ∀ i < 32,
      blockByte t (firstRow p) (atOff + i) = squeezeDigest (outLimb t (lastRow (p - 1))) i) ∧
    (dirBit t (firstRow p) = 1 → ∀ i < 32,
      blockByte t (firstRow p) (atOff + 32 + i) = squeezeDigest (outLimb t (lastRow (p - 1))) i) := by
  obtain ⟨hp_pos, hlinks⟩ := h.nodeLinks p hp atOff hnode
  have hblk := (keccakBlock_sound h.keccak (p := p - 1) (by unfold numRounds at *; omega)).2.2
  have hvalid : validLimbState (outLimb t (lastRow (p - 1))) := by
    intro j hj; rw [show lastRow (p - 1) = numRounds * (p - 1) + 23 from rfl, hblk j hj]; exact keccakFLimbs_valid _ j hj
  have hr : firstRow p < spec.geometry.height := by unfold firstRow numRounds at *; omega
  refine ⟨hp_pos, ?_, ?_⟩
  · intro hdir i hi
    let j := i / 2
    have hj : j < 16 := by omega
    have heq := hlinks j hj
    simp only [hdir, ↓reduceIte] at heq
    rw [← pairLE_squeezeDigest hvalid hj] at heq
    have hpair := pairLE_inj
      (squeezeDigest_valid _ (2 * j) (by omega)) (squeezeDigest_valid _ (2 * j + 1) (by omega))
      (blockByte_lt h.bitsDir hr (by omega)) (blockByte_lt h.bitsDir hr (by omega)) heq
    rcases (show i = 2 * j ∨ i = 2 * j + 1 by omega) with h0 | h1
    · rw [h0]; exact hpair.1.symm
    · rw [h1]; exact hpair.2.symm
  · intro hdir i hi
    let j := i / 2
    have hj : j < 16 := by omega
    have heq := hlinks j hj
    simp only [hdir, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at heq
    rw [← pairLE_squeezeDigest hvalid hj] at heq
    have hpair := pairLE_inj
      (squeezeDigest_valid _ (2 * j) (by omega)) (squeezeDigest_valid _ (2 * j + 1) (by omega))
      (blockByte_lt h.bitsDir hr (by omega)) (blockByte_lt h.bitsDir hr (by omega)) heq
    rcases (show i = 2 * j ∨ i = 2 * j + 1 by omega) with h0 | h1
    · rw [h0]; exact hpair.1.symm
    · rw [h1]; exact hpair.2.symm

-- Core Bridge Theorem 7: Carried output digest extraction (ungated or active gate).
theorem carried_output_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p : Nat} {co : CarriedOutSpec}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hco_fit : co.col + 32 ≤ spec.geometry.carried)
    (hout : (spec.perms[p]'hp).carriedOutput = some co)
    (hbytes : ∀ i < 32, t 0 (carryBase + co.col + i) < 256)
    (hactive : match co.gate with | none => True | some g => g < spec.geometry.carried ∧ t 0 (carryBase + g) = 1) :
    ∀ i < 32, t 0 (carryBase + co.col + i) = squeezeDigest (outLimb t (lastRow p)) i := by
  have hblk := (keccakBlock_sound h.keccak hfit).2.2
  have hvalid : validLimbState (outLimb t (lastRow p)) := by
    intro j hj; rw [show lastRow p = numRounds * p + 23 from rfl, hblk j hj]; exact keccakFLimbs_valid _ j hj
  have hlr : lastRow p < spec.geometry.height := by unfold lastRow numRounds at *; omega
  have hlinks := h.carriedOutputs p hp co hout
  intro i hi
  let j := i / 2
  have hj : j < 16 := by omega
  have heq := hlinks j hj
  have hsel1 : (match co.gate with | none => 1 | some g => t (lastRow p) (carryBase + g)) = 1 := by
    cases hg : co.gate with
    | none => rfl
    | some g =>
      rw [hg] at hactive
      dsimp only []
      rw [carried_invariant h hlr hactive.1, hactive.2]
  dsimp only [] at heq
  rw [hsel1, Nat.one_mul, Nat.mod_eq_of_lt (fSub_lt _ _)] at heq
  have hinv_lo : t (lastRow p) (carryBase + co.col + 2 * j) = t 0 (carryBase + co.col + 2 * j) := by
    rw [show carryBase + co.col + 2 * j = carryBase + (co.col + 2 * j) by omega]
    exact carried_invariant h hlr (by omega)
  have hinv_hi : t (lastRow p) (carryBase + co.col + 2 * j + 1) = t 0 (carryBase + co.col + (2 * j + 1)) := by
    rw [show carryBase + co.col + 2 * j + 1 = carryBase + (co.col + (2 * j + 1)) by omega,
        show carryBase + co.col + (2 * j + 1) = carryBase + (co.col + (2 * j + 1)) by omega]
    exact carried_invariant h hlr (by omega)
  rw [hinv_lo, hinv_hi] at heq
  have hlt1 : outLimb t (lastRow p) j < modulus := by have := hvalid j (by omega); unfold modulus; omega
  have hlt2 : pairLE (t 0 (carryBase + co.col + 2 * j)) (t 0 (carryBase + co.col + (2 * j + 1))) < modulus := by
    have h1 := hbytes (2 * j) (by omega)
    have h2 := hbytes (2 * j + 1) (by omega)
    unfold pairLE modulus; omega
  have heq_nat := (fSub_eq_zero_iff hlt1 hlt2).mp heq
  rw [← pairLE_squeezeDigest hvalid hj] at heq_nat
  have hpair := pairLE_inj
    (squeezeDigest_valid _ (2 * j) (by omega)) (squeezeDigest_valid _ (2 * j + 1) (by omega))
    (hbytes (2 * j) (by omega)) (hbytes (2 * j + 1) (by omega))
    (congrArg (· % modulus) heq_nat)
  rcases (show i = 2 * j ∨ i = 2 * j + 1 by omega) with h0 | h1
  · rw [h0]; exact hpair.1.symm
  · rw [h1]; exact hpair.2.symm

-- Core Bridge Theorem 8: Generic Merkle path extraction (works for depth 32 and depth 40!).
def treeNodeHash (tag : List Nat) (level : Nat) (left right : Digest32) : Digest32 :=
  taggedHash tag ([level] ++ bytesList left 32 ++ bytesList right 32)

def merkleRoot (tag : List Nat) (leaf : Digest32) (pos : Nat) (sibs : Nat → Digest32) : Nat → Digest32
  | 0 => leaf
  | l + 1 =>
    let cur := merkleRoot tag leaf pos sibs l
    if (pos / 2 ^ l) % 2 = 1 then
      treeNodeHash tag l (sibs l) cur
    else
      treeNodeHash tag l cur (sibs l)

def extractMerklePos (t : Trace) (p0 depth : Nat) : Nat :=
  packBits (fun l => dirBit t (firstRow (p0 + l))) depth

def extractMerkleSib (t : Trace) (p0 atOff l : Nat) : Digest32 :=
  fun i =>
    if i < 32 then
      if dirBit t (firstRow (p0 + l)) = 0 then
        blockByte t (firstRow (p0 + l)) (atOff + 32 + i)
      else
        blockByte t (firstRow (p0 + l)) (atOff + i)
    else 0

theorem merkleChain_sound {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv)
    {p0 depth : Nat} {tag : List Nat} {leaf : Digest32}
    (htag : tag.length + 1 + 64 + 1 < rateBytes)
    (hfit : numRounds * (p0 + depth) ≤ spec.geometry.height)
    (hlen : p0 + depth ≤ spec.perms.length)
    (hleaf : ∀ i < 32, squeezeDigest (outLimb t (lastRow (p0 - 1))) i = leaf i)
    (hnodes : ∀ (l : Nat) (hl : l < depth),
      (spec.perms[p0 + l]'(by omega)).first = true ∧
      (spec.perms[p0 + l]'(by omega)).nodeAt = some (tag.length + 1) ∧
      (∀ (k : Nat) (hk : k < tag.length),
        permSrcAt (spec.perms[p0 + l]'(by omega)) k = .const (tag[k]'hk)) ∧
      permSrcAt (spec.perms[p0 + l]'(by omega)) tag.length = .const l ∧
      (∀ i, tag.length + 65 ≤ i → i < rateBytes →
        permSrcAt (spec.perms[p0 + l]'(by omega)) i =
          .const (if i = tag.length + 65 then 0x01 else if i + 1 = rateBytes then 0x80 else 0))) :
    ∀ i < 32,
      squeezeDigest (outLimb t (lastRow (p0 + depth - 1))) i =
        merkleRoot tag leaf (extractMerklePos t p0 depth) (extractMerkleSib t p0 (tag.length + 1)) depth i := by
  have hstep : ∀ d, d ≤ depth → ∀ i < 32,
      squeezeDigest (outLimb t (lastRow (p0 + d - 1))) i =
        merkleRoot tag leaf (extractMerklePos t p0 depth) (extractMerkleSib t p0 (tag.length + 1)) d i := by
    intro d hle
    induction d with
    | zero =>
      intro i hi
      simpa [merkleRoot] using hleaf i hi
    | succ d ih =>
      have hd_lt : d < depth := by omega
      have hprev := ih (by omega)
      obtain ⟨hfirst, hnodeAt, htagSrc, hlvlSrc, hpadSrc⟩ := hnodes d hd_lt
      have hp_lt : p0 + d < spec.perms.length := by omega
      have hfit_d : numRounds * (p0 + d + 1) ≤ spec.geometry.height := by unfold numRounds at *; omega
      have hr_d : firstRow (p0 + d) < spec.geometry.height := by unfold firstRow numRounds at *; omega
      obtain ⟨_, hleft, hright⟩ := node_link_extract h hp_lt hfit_d (by omega) hnodeAt
      have hdir_le := dirBit_le_one h.bitsDir hr_d
      have hpos_bit : (extractMerklePos t p0 depth / 2 ^ d) % 2 = dirBit t (firstRow (p0 + d)) := by
        unfold extractMerklePos
        exact packBits_bit (fun l hl => dirBit_le_one h.bitsDir (by unfold firstRow numRounds at *; omega)) hd_lt
      -- Assemble the exact 1-block message for level `d`.
      let cur := merkleRoot tag leaf (extractMerklePos t p0 depth) (extractMerkleSib t p0 (tag.length + 1)) d
      let sib := extractMerkleSib t p0 (tag.length + 1) d
      let msg := tag ++ d :: (if dirBit t (firstRow (p0 + d)) = 1 then bytesList sib 32 ++ bytesList cur 32
                              else bytesList cur 32 ++ bytesList sib 32)
      have hmsg_len : msg.length = tag.length + 65 := by
        dsimp only [msg]
        split <;> simp [bytesList] <;> omega
      have hnum_blocks : numPadBlocks msg.length = 1 := by
        unfold numPadBlocks rateBytes at *; rw [hmsg_len]; omega
      have hblk_match : ∀ n < numPadBlocks msg.length, ∀ i < rateBytes,
          blockByte t (firstRow (p0 + d + n)) i = padByteAt msg (n * rateBytes + i) := by
        intro n hn i hi
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add]
        have hby := h.byteSources (p0 + d) hp_lt i hi
        unfold padByteAt; dsimp only []
        rw [hnum_blocks, Nat.one_mul]
        by_cases h1 : i < tag.length
        · have hsrc := htagSrc i h1
          rw [hsrc] at hby
          have hlt_m : i < msg.length := by rw [hmsg_len]; omega
          simp only [hlt_m, ↓reduceDIte]
          dsimp only [msg]
          rw [List.getElem_append_left h1]
          exact hby
        by_cases h2 : i = tag.length
        · subst h2
          rw [hlvlSrc] at hby
          have hlt_m : tag.length < msg.length := by rw [hmsg_len]; omega
          simp only [hlt_m, ↓reduceDIte]
          dsimp only [msg]
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp [hby]
        by_cases h3 : i < tag.length + 33
        · have hlt_m : i < msg.length := by rw [hmsg_len]; omega
          simp only [hlt_m, ↓reduceDIte]
          let k := i - (tag.length + 1)
          have hk : k < 32 := by omega
          have hi_eq : i = tag.length + 1 + k := by omega
          dsimp only [msg]
          rw [List.getElem_append_right (by omega)]
          have hsub1 : i - tag.length = k + 1 := by omega
          simp only [hsub1, List.getElem_cons_succ]
          rcases (show dirBit t (firstRow (p0 + d)) = 0 ∨ dirBit t (firstRow (p0 + d)) = 1 by omega) with hd0 | hd1
          · simp only [hd0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
            rw [List.getElem_append_left (by simp [bytesList, hk]), bytesList_getElem _ _ _ hk]
            rw [hi_eq, hleft hd0 k hk]
            exact hprev k hk
          · simp only [hd1, ↓reduceIte]
            rw [List.getElem_append_left (by simp [bytesList, hk]), bytesList_getElem _ _ _ hk]
            unfold sib extractMerkleSib
            simp only [hk, hd1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ← hi_eq]
        by_cases h4 : i < tag.length + 65
        · have hlt_m : i < msg.length := by rw [hmsg_len]; omega
          simp only [hlt_m, ↓reduceDIte]
          let k := i - (tag.length + 33)
          have hk : k < 32 := by omega
          have hi_eq : i = tag.length + 1 + 32 + k := by omega
          dsimp only [msg]
          rw [List.getElem_append_right (by omega)]
          have hsub1 : i - tag.length = (32 + k) + 1 := by omega
          simp only [hsub1, List.getElem_cons_succ]
          rcases (show dirBit t (firstRow (p0 + d)) = 0 ∨ dirBit t (firstRow (p0 + d)) = 1 by omega) with hd0 | hd1
          · simp only [hd0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
            rw [List.getElem_append_right (by simp [bytesList])]
            simp only [bytesList_length, show 32 + k - 32 = k by omega, bytesList_getElem _ _ _ hk]
            unfold sib extractMerkleSib
            simp only [hk, hd0, ↓reduceIte, ← hi_eq]
          · simp only [hd1, ↓reduceIte]
            rw [List.getElem_append_right (by simp [bytesList])]
            simp only [bytesList_length, show 32 + k - 32 = k by omega, bytesList_getElem _ _ _ hk]
            rw [hi_eq, hright hd1 k hk]
            exact hprev k hk
        · have hnot_m : ¬(i < msg.length) := by rw [hmsg_len]; omega
          have hnot_81 : ¬(i = msg.length ∧ i + 1 = rateBytes) := by rw [hmsg_len]; omega
          rw [dif_neg hnot_m, if_neg hnot_81, hmsg_len]
          have hsrc := hpadSrc i (by omega) hi
          rw [hsrc] at hby
          exact hby
      have hhash := (scheduled_hash_extract h (start := p0 + d) (msg := msg)
        (by rw [hnum_blocks]; exact hfit_d)
        (by rw [hnum_blocks]; omega)
        hfirst
        (fun n h1 hn => by rw [hnum_blocks] at hn; omega)
        hblk_match).1
      rw [hnum_blocks] at hhash
      intro i hi
      have hidx : p0 + (d + 1) - 1 = p0 + d + 1 - 1 := by omega
      rw [hidx, hhash i hi]
      unfold merkleRoot treeNodeHash taggedHash
      rw [hpos_bit]
      dsimp only [msg, cur, sib]
      split <;> simp only [List.cons_append, List.nil_append]
  exact hstep depth (Nat.le_refl depth)

-- Core Bridge Theorem 9: Filler & tail row isolation.
-- Any two full-height traces that agree on all scheduled rows `r < numRounds * P`
-- yield identical scheduled Keccak-f evaluations, identical scheduled block bytes,
-- identical direction bits, and identical carried witness values at every row `r < H`
-- (regardless of arbitrary satisfying filler permutations or tail rows).
theorem filler_tail_isolation {spec : StatementSpec} {t₁ t₂ : Trace} {pv : Nat → Nat}
    (h₁ : FullTraceSat spec t₁ pv) (h₂ : FullTraceSat spec t₂ pv)
    (hpos : 0 < spec.perms.length)
    (hsched : ∀ r < numRounds * spec.perms.length, ∀ col, t₁ r col = t₂ r col) :
    (∀ p < spec.perms.length, ∀ i < 100,
      outLimb t₁ (lastRow p) i = outLimb t₂ (lastRow p) i) ∧
    (∀ p < spec.perms.length, ∀ i < rateBytes,
      blockByte t₁ (firstRow p) i = blockByte t₂ (firstRow p) i) ∧
    (∀ p < spec.perms.length,
      dirBit t₁ (firstRow p) = dirBit t₂ (firstRow p)) ∧
    (∀ r < spec.geometry.height, ∀ c < spec.geometry.carried,
      t₁ r (carryBase + c) = t₂ r (carryBase + c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i _
    unfold outLimb lastRow
    have hlt : numRounds * p + 23 < numRounds * spec.perms.length := by unfold numRounds at *; omega
    split <;> exact hsched _ hlt _
  · intro p hp i _
    unfold blockByte packByte firstRow
    have hlt : numRounds * p < numRounds * spec.perms.length := by unfold numRounds at *; omega
    apply packBits_congr
    intro k _
    unfold blockBit
    exact hsched _ hlt _
  · intro p hp
    unfold dirBit firstRow
    have hlt : numRounds * p < numRounds * spec.perms.length := by unfold numRounds at *; omega
    exact hsched _ hlt _
  · intro r hr c hc
    rw [carried_invariant h₁ hr hc, carried_invariant h₂ hr hc]
    have h0 : 0 < numRounds * spec.perms.length := by unfold numRounds; omega
    exact hsched 0 h0 _

-- Core Bridge Theorem 10: Extracting exact carried byte values and `< 256` bounds.
theorem carried_byte_eq {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p i c : Nat}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hi : i < rateBytes) (hc : c < spec.geometry.carried)
    (hsrc : permSrcAt (spec.perms[p]'hp) i = .carried c) :
    t 0 (carryBase + c) < 256 ∧
    blockByte t (firstRow p) i = t 0 (carryBase + c) := by
  have hr : firstRow p < spec.geometry.height := by unfold firstRow numRounds at *; omega
  have hby := h.byteSources p hp i hi
  rw [hsrc] at hby
  dsimp only [] at hby
  rw [carried_invariant h hr hc] at hby
  have hlt1 : blockByte t (firstRow p) i < 256 := blockByte_lt h.bitsDir hr hi
  have hlt1m : blockByte t (firstRow p) i < modulus := by unfold modulus; omega
  have hlt2m : t 0 (carryBase + c) < modulus := h.carriedCanonical 0 (by omega) c hc
  have heq := mod_eq_of_lt_modulus hlt1m hlt2m hby
  exact ⟨by omega, heq⟩

theorem gated_byte_eq {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p i c g : Nat}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hi : i < rateBytes) (hc : c < spec.geometry.carried) (hg : g < spec.geometry.carried)
    (hsrc : permSrcAt (spec.perms[p]'hp) i = .gated c g) :
    (t 0 (carryBase + g) = 0 → blockByte t (firstRow p) i = 0) ∧
    (t 0 (carryBase + g) = 1 →
      t 0 (carryBase + c) < 256 ∧ blockByte t (firstRow p) i = t 0 (carryBase + c)) := by
  have hr : firstRow p < spec.geometry.height := by unfold firstRow numRounds at *; omega
  have hby := h.byteSources p hp i hi
  rw [hsrc] at hby
  dsimp only [] at hby
  rw [carried_invariant h hr hc, carried_invariant h hr hg] at hby
  have hlt1 : blockByte t (firstRow p) i < 256 := blockByte_lt h.bitsDir hr hi
  have hlt1m : blockByte t (firstRow p) i < modulus := by unfold modulus; omega
  have hlt2m : t 0 (carryBase + c) < modulus := h.carriedCanonical 0 (by omega) c hc
  constructor
  · intro hg0
    rw [hg0, Nat.zero_mul] at hby
    exact mod_eq_of_lt_modulus hlt1m (by unfold modulus; decide) hby
  · intro hg1
    rw [hg1, Nat.one_mul] at hby
    have heq := mod_eq_of_lt_modulus hlt1m hlt2m hby
    exact ⟨by omega, heq⟩

-- Core Bridge Theorem 11: LimbTie extraction (16-bit big-endian amount limb).
theorem limbTie_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p : Nat} {tie : LimbTie}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hhi : tie.hi < rateBytes) (hlo : tie.lo < rateBytes) (hc : tie.col < spec.geometry.carried)
    (hmem : tie ∈ (spec.perms[p]'hp).limbTies) :
    t 0 (carryBase + tie.col) =
      blockByte t (firstRow p) tie.hi * 256 + blockByte t (firstRow p) tie.lo := by
  have hr : firstRow p < spec.geometry.height := by unfold firstRow numRounds at *; omega
  have heq := h.limbTies p hp tie hmem
  rw [carried_invariant h hr hc] at heq
  have hb1 : blockByte t (firstRow p) tie.hi < 256 := blockByte_lt h.bitsDir hr hhi
  have hb2 : blockByte t (firstRow p) tie.lo < 256 := blockByte_lt h.bitsDir hr hlo
  have hlt1 : blockByte t (firstRow p) tie.hi * 256 + blockByte t (firstRow p) tie.lo < modulus := by
    unfold modulus; omega
  have hlt2 : t 0 (carryBase + tie.col) < modulus := h.carriedCanonical 0 (by omega) tie.col hc
  exact (mod_eq_of_lt_modulus hlt1 hlt2 heq).symm

-- Core Bridge Theorem 12: 96-bit natural-number conservation extraction.
theorem conservation_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {cons : ConservationSpec}
    (hcons : spec.conservation = some cons)
    (hH : 0 < spec.geometry.height)
    (hcarries_fit : cons.carries + 10 ≤ spec.geometry.carried)
    {vWord remWord : Nat → Nat}
    (hv : validAmountWord vWord) (hrem : validAmountWord remWord)
    (hout_z : ∀ i < 20, pv (cons.out + i) = 0)
    (hfee_z : ∀ i < 20, pv (cons.fee + i) = 0)
    (hout_fit : cons.out + 32 ≤ spec.geometry.numPublic)
    (hfee_fit : cons.fee + 32 ≤ spec.geometry.numPublic)
    (hv_ties : ∀ j < 6, t 0 (carryBase + cons.v + j) = amountLimb vWord j)
    (hrem_ties : ∀ j < 6, t 0 (carryBase + cons.remainder + j) = amountLimb remWord j) :
    amount96 vWord < 2 ^ 96 ∧
    amount96 (fun i => pv (cons.out + i)) < 2 ^ 96 ∧
    amount96 remWord < 2 ^ 96 ∧
    amount96 (fun i => pv (cons.fee + i)) < 2 ^ 96 ∧
    amount96 vWord =
      amount96 (fun i => pv (cons.out + i)) +
      amount96 remWord +
      amount96 (fun i => pv (cons.fee + i)) := by
  obtain ⟨hcarries, hstep⟩ := h.conservationSat cons hcons
  have ho : validAmountWord (fun i => pv (cons.out + i)) :=
    ⟨hout_z, fun i hi => h.pvBytes (cons.out + i) (by omega)⟩
  have hf : validAmountWord (fun i => pv (cons.fee + i)) :=
    ⟨hfee_z, fun i hi => h.pvBytes (cons.fee + i) (by omega)⟩
  have hc0 : carryValOf t cons.carries 0 = 0 := by simp [carryValOf]
  have hc6 : carryValOf t cons.carries 6 = 0 := by simp [carryValOf]
  have hcb : ∀ j ≤ 6, carryValOf t cons.carries j ≤ 2 := by
    intro j hj
    unfold carryValOf
    by_cases h06 : j = 0 ∨ j = 6
    · simp [h06]
    · simp only [h06, ↓reduceIte]
      obtain ⟨hb0, hb1, hprod⟩ := hcarries j (by omega) (by omega)
      have hc0_lt : t 0 (carryBase + cons.carries + 2 * (j - 1)) < modulus := by
        rw [show carryBase + cons.carries + 2 * (j - 1) = carryBase + (cons.carries + 2 * (j - 1)) by omega]
        exact h.carriedCanonical 0 hH _ (by omega)
      have hc1_lt : t 0 (carryBase + cons.carries + 2 * (j - 1) + 1) < modulus := by
        rw [show carryBase + cons.carries + 2 * (j - 1) + 1 = carryBase + (cons.carries + 2 * (j - 1) + 1) by omega]
        exact h.carriedCanonical 0 hH _ (by omega)
      rcases asBit hc0_lt hb0 with h0 | h0 <;> rcases asBit hc1_lt hb1 with h1 | h1
      · rw [h0, h1]; omega
      · rw [h0, h1]; omega
      · rw [h0, h1]; omega
      · rw [h0, h1] at hprod
        have : (1 * 1) % modulus = 1 := by decide
        omega
  have hstep' : ∀ j < 6,
      (amountLimb (fun i => pv (cons.out + i)) j + amountLimb remWord j +
       amountLimb (fun i => pv (cons.fee + i)) j + carryValOf t cons.carries j) % modulus =
      (amountLimb vWord j + 65536 * carryValOf t cons.carries (j + 1)) % modulus := by
    intro j hj
    have hs := hstep j hj
    rw [hv_ties j hj, hrem_ties j hj] at hs
    exact hs
  exact conservation_nat_sound hv ho hrem hf hc0 hc6 hcb hstep'

-- Core Bridge Theorem 13: Override switch extraction.
theorem switch_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {sw : SwitchSpec}
    (hsw : spec.switch = some sw)
    (hH : 0 < spec.geometry.height)
    (hbit_fit : sw.bit < spec.geometry.carried)
    (hlen : 255 * sw.nonzeroLen < modulus)
    (hbytes : ∀ k < sw.nonzeroLen, t 0 (carryBase + sw.nonzero + k) < 256) :
    (t 0 (carryBase + sw.bit) = 0 ∨ t 0 (carryBase + sw.bit) = 1) ∧
    (t 0 (carryBase + sw.bit) = 1 → ∃ k < sw.nonzeroLen, t 0 (carryBase + sw.nonzero + k) ≠ 0) := by
  obtain ⟨hbit, hprod⟩ := h.switchSat sw hsw
  have h01 := asBit (h.carriedCanonical 0 hH sw.bit hbit_fit) hbit
  refine ⟨h01, ?_⟩
  intro h1
  rw [h1, Nat.one_mul, Nat.mod_eq_of_lt (fSub_lt _ _)] at hprod
  have hmul1 : fMul (sumN (fun k => t 0 (carryBase + sw.nonzero + k)) sw.nonzeroLen)
                    (t 0 (carryBase + sw.inverse)) = 1 :=
    (fSub_eq_zero_iff (Nat.mod_lt _ (by unfold modulus; decide)) (by unfold modulus; decide)).mp hprod
  exact sum_inv_nonzero hlen hbytes hmul1

-- Core Bridge Theorem 14: DataHold strict ordering extraction (`low < marker ∧ (marker < next ∨ next = 0)`).
theorem ordering_extract {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {ord : OrderingSpec}
    (hord : spec.ordering = some ord)
    (hfit : numRounds * (ord.markerPerm + 2) ≤ spec.geometry.height)
    (hval_fit : ord.valueAt + 32 ≤ rateBytes)
    (hnext_fit : ord.nextAt + 32 ≤ rateBytes) :
    let mRow := lastRow ord.markerPerm
    let lRow := firstRow (ord.markerPerm + 1)
    let marker := squeezeDigest (outLimb t mRow)
    let low := fun i => blockByte t lRow (ord.valueAt + i)
    let next := fun i => blockByte t lRow (ord.nextAt + i)
    readBE low 32 < readBE marker 32 ∧
    (readBE marker 32 < readBE next 32 ∨ ∀ i < 32, next i = 0) := by
  obtain ⟨hlink, hlow_step, hlow_b0, hhigh_step, hzero_sum, hhigh_gate⟩ := h.orderingSat ord hord
  have hm_lt : lastRow ord.markerPerm < spec.geometry.height := by unfold lastRow numRounds at *; omega
  have hl_lt : firstRow (ord.markerPerm + 1) < spec.geometry.height := by unfold firstRow numRounds at *; omega
  have hblk := (keccakBlock_sound h.keccak (p := ord.markerPerm) (by unfold numRounds at *; omega)).2.2
  have hvalid : validLimbState (outLimb t (lastRow ord.markerPerm)) := by
    intro j hj
    rw [show lastRow ord.markerPerm = numRounds * ord.markerPerm + 23 from rfl, hblk j hj]
    exact keccakFLimbs_valid _ j hj
  -- Match `markerB` on `mRow` to `squeezeDigest (outLimb t mRow)`.
  have hmarker_eq : ∀ i < 32,
      blockByte t (lastRow ord.markerPerm) (ordMarkerBit / 8 + i) =
      squeezeDigest (outLimb t (lastRow ord.markerPerm)) i := by
    intro i hi
    let j := i / 2
    have hj : j < 16 := by omega
    have heq := hlink j hj
    rw [← pairLE_squeezeDigest hvalid hj] at heq
    have hpair := pairLE_inj
      (squeezeDigest_valid _ (2 * j) (by omega)) (squeezeDigest_valid _ (2 * j + 1) (by omega))
      (blockByte_lt h.bitsDir hm_lt (by unfold ordMarkerBit rateBytes; omega))
      (blockByte_lt h.bitsDir hm_lt (by unfold ordMarkerBit rateBytes; omega)) heq
    rcases (show i = 2 * j ∨ i = 2 * j + 1 by omega) with h0 | h1
    · rw [h0]; exact hpair.1.symm
    · rw [h1]; exact hpair.2.symm
  have hlow_lt_256 : ∀ i < 32, blockByte t (firstRow (ord.markerPerm + 1)) (ord.valueAt + i) < 256 :=
    fun i hi => blockByte_lt h.bitsDir hl_lt (by omega)
  have hnext_lt_256 : ∀ i < 32, blockByte t (firstRow (ord.markerPerm + 1)) (ord.nextAt + i) < 256 :=
    fun i hi => blockByte_lt h.bitsDir hl_lt (by omega)
  have hmk_lt_256 : ∀ i < 32, blockByte t (lastRow ord.markerPerm) (ordMarkerBit / 8 + i) < 256 :=
    fun i hi => blockByte_lt h.bitsDir hm_lt (by unfold ordMarkerBit rateBytes; omega)
  have hld_lt_256 : ∀ i < 32, blockByte t (lastRow ord.markerPerm) (ordLowDiffBit / 8 + i) < 256 :=
    fun i hi => blockByte_lt h.bitsDir hm_lt (by unfold ordLowDiffBit rateBytes; omega)
  have hhd_lt_256 : ∀ i < 32, blockByte t (lastRow ord.markerPerm) (ordHighDiffBit / 8 + i) < 256 :=
    fun i hi => blockByte_lt h.bitsDir hm_lt (by unfold ordHighDiffBit rateBytes; omega)
  have hlb_le1 : ∀ i < 32, (if i < 32 then blockBit t (lastRow ord.markerPerm) (ordLowBorrowBit + i) else 0) ≤ 1 := by
    intro i hi; simp only [hi, ↓reduceIte]
    exact blockBit_le_one h.bitsDir hm_lt (by unfold ordLowBorrowBit numBits; omega)
  have hhb_le1 : ∀ i < 32, (if i < 32 then blockBit t (lastRow ord.markerPerm) (ordHighBorrowBit + i) else 0) ≤ 1 := by
    intro i hi; simp only [hi, ↓reduceIte]
    exact blockBit_le_one h.bitsDir hm_lt (by unfold ordHighBorrowBit numBits; omega)
  have hlt_low : readBE (fun i => blockByte t (firstRow (ord.markerPerm + 1)) (ord.valueAt + i)) 32 <
      readBE (fun i => blockByte t (lastRow ord.markerPerm) (ordMarkerBit / 8 + i)) 32 :=
    subBorrow_lt_sound hlow_lt_256 hmk_lt_256 hld_lt_256 hlb_le1 (by simp) hlow_step hlow_b0
  have hrb_eq : readBE (fun i => blockByte t (lastRow ord.markerPerm) (ordMarkerBit / 8 + i)) 32 =
      readBE (squeezeDigest (outLimb t (lastRow ord.markerPerm))) 32 :=
    readBE_congr hmarker_eq
  rw [hrb_eq] at hlt_low
  refine ⟨hlt_low, ?_⟩
  have hzn_le : blockBit t (lastRow ord.markerPerm) ordZeroNextBit ≤ 1 :=
    blockBit_le_one h.bitsDir hm_lt (by unfold ordZeroNextBit numBits; decide)
  rcases (show blockBit t (lastRow ord.markerPerm) ordZeroNextBit = 0 ∨
               blockBit t (lastRow ord.markerPerm) ordZeroNextBit = 1 by omega) with hz0 | hz1
  · left
    rw [hz0] at hhigh_gate
    have hhb0_le : (if (0 : Nat) < 32 then blockBit t (lastRow ord.markerPerm) (ordHighBorrowBit + 0) else 0) ≤ 1 :=
      hhb_le1 0 (by decide)
    have hhb0_eq1 : (if (0 : Nat) < 32 then blockBit t (lastRow ord.markerPerm) (ordHighBorrowBit + 0) else 0) = 1 := by
      simp only [Nat.sub_zero, Nat.one_mul] at hhigh_gate
      have hlt_m : 1 - (if (0 : Nat) < 32 then blockBit t (lastRow ord.markerPerm) (ordHighBorrowBit + 0) else 0) < modulus := by
        unfold modulus; omega
      rw [Nat.mod_eq_of_lt hlt_m] at hhigh_gate
      omega
    have hlt_high := subBorrow_lt_sound hmk_lt_256 hnext_lt_256 hhd_lt_256 hhb_le1 (by simp) hhigh_step hhb0_eq1
    rwa [hrb_eq] at hlt_high
  · right
    rw [hz1, Nat.one_mul] at hzero_sum
    exact (sum_mod_eq_zero_iff (by unfold modulus; decide) hnext_lt_256).mp hzero_sum

end Ghost.Circuits

#print axioms Ghost.Circuits.all7_geometry_partitions
#print axioms Ghost.Circuits.wraparound_breaks_stepFlags
#print axioms Ghost.Circuits.carried_invariant
#print axioms Ghost.Circuits.scheduled_perm_extract
#print axioms Ghost.Circuits.scheduled_hash_extract
#print axioms Ghost.Circuits.public_output_extract
#print axioms Ghost.Circuits.prev_link_extract
#print axioms Ghost.Circuits.node_link_extract
#print axioms Ghost.Circuits.carried_output_extract
#print axioms Ghost.Circuits.merkleChain_sound
#print axioms Ghost.Circuits.filler_tail_isolation
#print axioms Ghost.Circuits.carried_byte_eq
#print axioms Ghost.Circuits.gated_byte_eq
#print axioms Ghost.Circuits.limbTie_extract
#print axioms Ghost.Circuits.conservation_extract
#print axioms Ghost.Circuits.switch_extract
#print axioms Ghost.Circuits.ordering_extract
