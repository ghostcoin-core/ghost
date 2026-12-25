/- Generic O(N) schedule-driven hash/Merkle extractors tied directly to `ScheduleSpecs.lean`
   via kernel-checked `decide` lemmas, followed by the unified `L1–L6` full-height
   soundness theorem for `CoinRevealV2` over independently supplied `fields : Fin 623 → Nat`
   and `digest : Fin 32 → Nat`. -/
import CrossType

namespace Ghost.Circuits

-- Public value packing for independently supplied `fields` and `digest`.
def extendFin {N : Nat} (f : Fin N → Nat) (k : Nat) : Nat :=
  if hk : k < N then f ⟨k, hk⟩ else 0

def appendPublic {N : Nat} (fields : Fin N → Nat) (digest : Fin 32 → Nat) (k : Nat) : Nat :=
  if hk : k < N then fields ⟨k, hk⟩
  else if hd : k - N < 32 then digest ⟨k - N, hd⟩
  else 0

theorem appendPublic_left {N : Nat} (fields : Fin N → Nat) (digest : Fin 32 → Nat)
    {k : Nat} (hk : k < N) :
    appendPublic fields digest k = fields ⟨k, hk⟩ := by
  unfold appendPublic; simp [hk]

theorem appendPublic_right {N : Nat} (fields : Fin N → Nat) (digest : Fin 32 → Nat)
    {i : Nat} (hi : i < 32) :
    appendPublic fields digest (N + i) = digest ⟨i, hi⟩ := by
  unfold appendPublic
  have hnot : ¬(N + i < N) := by omega
  have hsub : N + i - N = i := by omega
  simp [hnot, hsub, hi]

theorem appendPublic_extendFin {N : Nat} (fields : Fin N → Nat) (digest : Fin 32 → Nat)
    {k : Nat} (hk : k < N) :
    appendPublic fields digest k = extendFin fields k := by
  unfold appendPublic extendFin; simp [hk]

-- Linear-time Keccak padding source tail.
def padTailSrcs (len : Nat) : List ByteSrc :=
  let rem := numPadBlocks len * rateBytes - len
  if rem = 1 then [ByteSrc.const 0x81]
  else ByteSrc.const 0x01 :: (List.replicate (rem - 2) (ByteSrc.const 0) ++ [ByteSrc.const 0x80])

theorem padTailSrcs_length (len : Nat) :
    (padTailSrcs len).length = numPadBlocks len * rateBytes - len := by
  have hrem : 1 ≤ numPadBlocks len * rateBytes - len := by
    unfold numPadBlocks rateBytes; omega
  unfold padTailSrcs
  dsimp only []
  split <;> simp <;> omega

theorem padTailSrcs_getElem (len j : Nat) (hj : j < (padTailSrcs len).length) :
    (padTailSrcs len)[j]'hj =
      ByteSrc.const (
        let total := numPadBlocks len * rateBytes
        let pos := len + j
        if pos = len ∧ pos + 1 = total then 0x81
        else if pos = len then 0x01
        else if pos + 1 = total then 0x80
        else 0) := by
  have hlen := padTailSrcs_length len
  have hrem_pos : 1 ≤ numPadBlocks len * rateBytes - len := by unfold numPadBlocks rateBytes; omega
  unfold padTailSrcs at hj ⊢
  by_cases h1 : numPadBlocks len * rateBytes - len = 1
  · simp only [h1, ↓reduceIte] at hj ⊢
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    have heq : len + 0 = len ∧ len + 0 + 1 = numPadBlocks len * rateBytes := by omega
    simp [heq]
  · simp only [h1, ↓reduceIte] at hj ⊢
    have hnot81 : ¬(len + j = len ∧ len + j + 1 = numPadBlocks len * rateBytes) := by omega
    simp only [hnot81, ↓reduceIte]
    cases j with
    | zero =>
      simp
    | succ j' =>
      have hne0 : ¬(len + (j' + 1) = len) := by omega
      simp only [hne0, ↓reduceIte, List.getElem_cons_succ]
      by_cases hlast : j' < numPadBlocks len * rateBytes - len - 2
      · rw [List.getElem_append_left (by simp; omega)]
        have hnot80 : ¬(len + (j' + 1) + 1 = numPadBlocks len * rateBytes) := by omega
        simp [hnot80]
      · rw [List.getElem_append_right (by simp; omega)]
        have hj_eq : j' = numPadBlocks len * rateBytes - len - 2 := by simp at hj; omega
        have his80 : len + (j' + 1) + 1 = numPadBlocks len * rateBytes := by omega
        rw [if_pos his80]
        simp [hj_eq]

-- Helper: flatMap of equal-length blocks indexes cleanly at `n * rateBytes + i`.
private theorem flatMap_fixed_getElem {α : Type} (f : Nat → List α) (nb B : Nat)
    (hlen : ∀ n < nb, (f n).length = B)
    (n i : Nat) (hn : n < nb) (hi : i < B) :
    ∃ h : n * B + i < ((List.range nb).flatMap f).length,
      ((List.range nb).flatMap f)[n * B + i]'h = (f n)[i]'(by rw [hlen n hn]; exact hi) := by
  have hlen_all : ∀ m, (∀ k < m, (f k).length = B) → ((List.range m).flatMap f).length = m * B := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ihm (fun k hk => hm k (by omega))]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hm m (by omega), Nat.succ_mul]
  induction nb generalizing n with
  | zero => omega
  | succ nb ih =>
    have hlen_prefix : ((List.range nb).flatMap f).length = nb * B :=
      hlen_all nb (fun k hk => hlen k (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hlt : n < nb
    · obtain ⟨h1, h2⟩ := ih (fun k hk => hlen k (by omega)) n hlt
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left h1]
      exact h2
    · have hneq : n = nb := by omega
      subst hneq
      have htot : n * B + i < ((List.range n).flatMap f ++ f n).length := by
        rw [List.length_append, hlen_prefix, hlen n (by omega)]; omega
      refine ⟨htot, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp [hlen_prefix]

-- O(N) computable schedule checker for any multi-block hash.
def concatPerms (spec : StatementSpec) (start nb : Nat) : List ByteSrc :=
  (List.range nb).flatMap (fun n =>
    match spec.perms[start + n]? with
    | some perm => expandRuns perm.runs
    | none => [])

def checkHashSpec (spec : StatementSpec) (start : Nat) (msgSrcs : List ByteSrc) : Bool :=
  let nb := numPadBlocks msgSrcs.length
  decide (start + nb ≤ spec.perms.length) &&
  decide (numRounds * (start + nb) ≤ spec.geometry.height) &&
  (List.range nb).all (fun n =>
    match spec.perms[start + n]? with
    | some perm => (perm.first == (n == 0)) && ((expandRuns perm.runs).length == rateBytes)
    | none => false) &&
  (concatPerms spec start nb == msgSrcs ++ padTailSrcs msgSrcs.length)

theorem checkHashSpec_extract {spec : StatementSpec} {start : Nat} {msgSrcs : List ByteSrc}
    (hchk : checkHashSpec spec start msgSrcs = true) :
    start + numPadBlocks msgSrcs.length ≤ spec.perms.length ∧
    numRounds * (start + numPadBlocks msgSrcs.length) ≤ spec.geometry.height ∧
    (∀ (n : Nat) (_ : n < numPadBlocks msgSrcs.length),
      (spec.perms[start + n]'(by
        unfold checkHashSpec at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        omega)).first = (n == 0) ∧
      (expandRuns (spec.perms[start + n]'(by
        unfold checkHashSpec at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        omega)).runs).length = rateBytes) ∧
    concatPerms spec start (numPadBlocks msgSrcs.length) = msgSrcs ++ padTailSrcs msgSrcs.length := by
  unfold checkHashSpec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hlen, hfit⟩, hall⟩, hcat⟩ := hchk
  refine ⟨hlen, hfit, ?_, hcat⟩
  intro n hn
  have hn' := hall n hn
  have hp : start + n < spec.perms.length := by omega
  rw [List.getElem?_eq_getElem hp] at hn'
  simpa using hn'

theorem permSrcAt_of_checkHashSpec {spec : StatementSpec} {start : Nat} {msgSrcs : List ByteSrc}
    (hchk : checkHashSpec spec start msgSrcs = true)
    {n i : Nat} (hn : n < numPadBlocks msgSrcs.length) (hi : i < rateBytes)
    (hp : start + n < spec.perms.length) :
    permSrcAt (spec.perms[start + n]'hp) i =
      if hlt : n * rateBytes + i < msgSrcs.length then
        msgSrcs[n * rateBytes + i]'hlt
      else
        ByteSrc.const (
          let total := numPadBlocks msgSrcs.length * rateBytes
          let pos := n * rateBytes + i
          if pos = msgSrcs.length ∧ pos + 1 = total then 0x81
          else if pos = msgSrcs.length then 0x01
          else if pos + 1 = total then 0x80
          else 0) := by
  obtain ⟨hlen, _, hall, hcat⟩ := checkHashSpec_extract hchk
  let f : Nat → List ByteSrc := fun m =>
    match spec.perms[start + m]? with
    | some perm => expandRuns perm.runs
    | none => []
  have hflen : ∀ m < numPadBlocks msgSrcs.length, (f m).length = rateBytes := by
    intro m hm
    dsimp only [f]
    have hpm : start + m < spec.perms.length := by omega
    rw [List.getElem?_eq_getElem hpm]
    exact (hall m hm).2
  obtain ⟨hidx, hget⟩ := flatMap_fixed_getElem f (numPadBlocks msgSrcs.length) rateBytes hflen n i hn hi
  have hfn : f n = expandRuns (spec.perms[start + n]'hp).runs := by
    dsimp only [f]
    rw [List.getElem?_eq_getElem hp]
  have hps : permSrcAt (spec.perms[start + n]'hp) i = (f n)[i]'(by rw [hflen n hn]; exact hi) := by
    unfold permSrcAt
    have hlen_n : (expandRuns (spec.perms[start + n]'hp).runs).length = rateBytes := (hall n hn).2
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [hfn]
  rw [hps, ← hget]
  have hcat_get : ((List.range (numPadBlocks msgSrcs.length)).flatMap f)[n * rateBytes + i]'hidx =
      (msgSrcs ++ padTailSrcs msgSrcs.length)[n * rateBytes + i]'(by rw [← hcat]; exact hidx) := by
    congr 1
  rw [hcat_get]
  by_cases hlt : n * rateBytes + i < msgSrcs.length
  · simp only [hlt, ↓reduceDIte]
    rw [List.getElem_append_left hlt]
  · simp only [hlt, ↓reduceDIte]
    rw [List.getElem_append_right (by omega)]
    have hmul_lt : n * rateBytes + i < numPadBlocks msgSrcs.length * rateBytes := by
      have hle : n + 1 ≤ numPadBlocks msgSrcs.length := hn
      have hml := Nat.mul_le_mul_right rateBytes hle
      rw [Nat.succ_mul] at hml
      omega
    have hj : n * rateBytes + i - msgSrcs.length < (padTailSrcs msgSrcs.length).length := by
      rw [padTailSrcs_length]; omega
    rw [padTailSrcs_getElem msgSrcs.length _ hj]
    have hsum : msgSrcs.length + (n * rateBytes + i - msgSrcs.length) = n * rateBytes + i := by omega
    simp only [hsum]

theorem permSrcAt_pos_of_checkHashSpec {spec : StatementSpec} {start : Nat} {msgSrcs : List ByteSrc}
    (hchk : checkHashSpec spec start msgSrcs = true)
    {pos : Nat} (hpos : pos < msgSrcs.length)
    (hp : start + pos / rateBytes < spec.perms.length) :
    permSrcAt (spec.perms[start + pos / rateBytes]'hp) (pos % rateBytes) = msgSrcs[pos]'hpos := by
  have hr : rateBytes = 136 := rfl
  have hi : pos % rateBytes < rateBytes := Nat.mod_lt pos (by decide)
  have hn : pos / rateBytes < numPadBlocks msgSrcs.length := by
    unfold numPadBlocks; rw [hr] at *; omega
  have h := permSrcAt_of_checkHashSpec hchk hn hi hp
  have hdiv : pos / rateBytes * rateBytes + pos % rateBytes = pos := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod pos rateBytes
  simp only [hdiv, hpos, ↓reduceDIte] at h
  exact h

-- O(1) structural slice matching over `expandRuns`.
def SliceAt (srcs : List ByteSrc) (off : Nat) (sub : List ByteSrc) : Prop :=
  ∃ (_ : off + sub.length ≤ srcs.length),
    ∀ (k : Nat) (hk : k < sub.length), srcs[off + k]'(by omega) = sub[k]'hk

theorem SliceAt_head (a b : List ByteSrc) : SliceAt (a ++ b) 0 a := by
  refine ⟨by simp, fun k hk => ?_⟩
  simp only [Nat.zero_add]
  exact List.getElem_append_left hk

theorem SliceAt_tail (a b sub : List ByteSrc) (off : Nat) (h : SliceAt b off sub) :
    SliceAt (a ++ b) (a.length + off) sub := by
  refine ⟨by rw [List.length_append]; have := h.1; omega, fun k hk => ?_⟩
  rw [List.getElem_append_right (by omega)]
  have hidx : a.length + off + k - a.length = off + k := by omega
  simp only [hidx]
  exact h.2 k hk

theorem SliceAt_skip {a b sub : List ByteSrc} {off : Nat}
    (h : SliceAt b off sub) :
    SliceAt (a ++ b) (a.length + off) sub :=
  SliceAt_tail a b sub off h

theorem SliceAt_at {xs sub : List ByteSrc} {m n : Nat}
    (h : SliceAt xs m sub) (heq : n = m) :
    SliceAt xs n sub := by
  subst heq; exact h

theorem expandRun_length_const (vs : List Nat) : (expandRun (.constRun vs)).length = vs.length := by
  simp [expandRun]
theorem expandRun_length_zero (n : Nat) : (expandRun (.zeroRun n)).length = n := by
  simp [expandRun]
theorem expandRun_length_pub (s n : Nat) : (expandRun (.publicRun s n)).length = n := by
  simp [expandRun]
theorem expandRun_length_carried (s n : Nat) : (expandRun (.carriedRun s n)).length = n := by
  simp [expandRun]
theorem expandRun_length_gated (s g n : Nat) : (expandRun (.gatedRun s g n)).length = n := by
  simp [expandRun]
theorem expandRun_length_free (n : Nat) : (expandRun (.freeRun n)).length = n := by
  simp [expandRun]
theorem expandRun_length_prev (s n : Nat) : (expandRun (.prevRun s n)).length = n := by
  simp [expandRun]

-- Segment-level agreement between trace `blockByte`s and a message `List Nat`.
def MsgBytesAgree (t : Trace) (start off : Nat) (msg : List Nat) : Prop :=
  ∀ (k : Nat) (hk : k < msg.length),
    blockByte t (firstRow (start + (off + k) / rateBytes)) ((off + k) % rateBytes) = msg[k]'hk

theorem MsgBytesAgree_append {t : Trace} {start off : Nat} {a b : List Nat}
    (ha : MsgBytesAgree t start off a)
    (hb : MsgBytesAgree t start (off + a.length) b) :
    MsgBytesAgree t start off (a ++ b) := by
  intro k hk
  by_cases hka : k < a.length
  · rw [List.getElem_append_left hka]
    exact ha k hka
  · rw [List.getElem_append_right (by omega)]
    have hk' : k - a.length < b.length := by simp at hk; omega
    have hidx : off + a.length + (k - a.length) = off + k := by omega
    have := hb (k - a.length) hk'
    rwa [hidx] at this

theorem MsgBytesAgree_constSlice {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {start off : Nat} {msgSrcs : List ByteSrc} {xs : List Nat}
    (hchk : checkHashSpec spec start msgSrcs = true)
    (hslice : SliceAt msgSrcs off (expandRun (.constRun xs))) :
    MsgBytesAgree t start off xs := by
  intro k hk
  have hbound := hslice.1
  simp only [expandRun_length_const] at hbound
  have hpos : off + k < msgSrcs.length := by omega
  have hr : rateBytes = 136 := rfl
  have hn : (off + k) / rateBytes < numPadBlocks msgSrcs.length := by unfold numPadBlocks; rw [hr] at *; omega
  have hp : start + (off + k) / rateBytes < spec.perms.length := by
    have := (checkHashSpec_extract hchk).1; omega
  have hps := permSrcAt_pos_of_checkHashSpec hchk hpos hp
  have hs := hslice.2 k (by simp [expandRun, hk])
  simp only [expandRun, List.getElem_map] at hs
  rw [hs] at hps
  have hby := h.byteSources (start + (off + k) / rateBytes) hp ((off + k) % rateBytes) (Nat.mod_lt _ (by decide))
  rw [hps] at hby
  exact hby

theorem MsgBytesAgree_zeroSlice {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {start off len : Nat} {msgSrcs : List ByteSrc}
    (hchk : checkHashSpec spec start msgSrcs = true)
    (hslice : SliceAt msgSrcs off (expandRun (.zeroRun len))) :
    MsgBytesAgree t start off (List.replicate len 0) := by
  intro k hk
  simp only [List.length_replicate] at hk
  rw [List.getElem_replicate]
  have hbound := hslice.1
  simp only [expandRun_length_zero] at hbound
  have hpos : off + k < msgSrcs.length := by omega
  have hr : rateBytes = 136 := rfl
  have hn : (off + k) / rateBytes < numPadBlocks msgSrcs.length := by unfold numPadBlocks; rw [hr] at *; omega
  have hp : start + (off + k) / rateBytes < spec.perms.length := by
    have := (checkHashSpec_extract hchk).1; omega
  have hps := permSrcAt_pos_of_checkHashSpec hchk hpos hp
  have hs := hslice.2 k (by simp [expandRun, hk])
  simp only [expandRun, List.getElem_replicate] at hs
  rw [hs] at hps
  have hby := h.byteSources (start + (off + k) / rateBytes) hp ((off + k) % rateBytes) (Nat.mod_lt _ (by decide))
  rw [hps] at hby
  exact hby

theorem MsgBytesAgree_pubSlice {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {start off pubOff len : Nat} {msgSrcs : List ByteSrc}
    (hchk : checkHashSpec spec start msgSrcs = true)
    (hslice : SliceAt msgSrcs off (expandRun (.publicRun pubOff len))) :
    MsgBytesAgree t start off (bytesList (fun k => pv (pubOff + k)) len) := by
  intro k hk
  simp only [bytesList_length] at hk
  rw [bytesList_getElem _ _ _ hk]
  have hbound := hslice.1
  simp only [expandRun_length_pub] at hbound
  have hpos : off + k < msgSrcs.length := by omega
  have hr : rateBytes = 136 := rfl
  have hn : (off + k) / rateBytes < numPadBlocks msgSrcs.length := by unfold numPadBlocks; rw [hr] at *; omega
  have hp : start + (off + k) / rateBytes < spec.perms.length := by
    have := (checkHashSpec_extract hchk).1; omega
  have hps := permSrcAt_pos_of_checkHashSpec hchk hpos hp
  have hs := hslice.2 k (by simp [expandRun, hk])
  simp only [expandRun, List.getElem_map, List.getElem_range] at hs
  rw [hs] at hps
  have hby := h.byteSources (start + (off + k) / rateBytes) hp ((off + k) % rateBytes) (Nat.mod_lt _ (by decide))
  rw [hps] at hby
  exact hby

theorem MsgBytesAgree_carriedSlice {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {start off cOff len : Nat} {msgSrcs : List ByteSrc}
    (hchk : checkHashSpec spec start msgSrcs = true)
    (hc_fit : cOff + len ≤ spec.geometry.carried)
    (hslice : SliceAt msgSrcs off (expandRun (.carriedRun cOff len))) :
    (∀ k < len, t 0 (carryBase + (cOff + k)) < 256) ∧
    MsgBytesAgree t start off (bytesList (fun k => t 0 (carryBase + (cOff + k))) len) := by
  have hbound := hslice.1
  simp only [expandRun_length_carried] at hbound
  have heach : ∀ k < len,
      t 0 (carryBase + (cOff + k)) < 256 ∧
      blockByte t (firstRow (start + (off + k) / rateBytes)) ((off + k) % rateBytes) =
        t 0 (carryBase + (cOff + k)) := by
    intro k hk
    have hpos : off + k < msgSrcs.length := by omega
    have hr : rateBytes = 136 := rfl
    have hn : (off + k) / rateBytes < numPadBlocks msgSrcs.length := by unfold numPadBlocks; rw [hr] at *; omega
    obtain ⟨hlen, hfit, _, _⟩ := checkHashSpec_extract hchk
    have hp : start + (off + k) / rateBytes < spec.perms.length := by omega
    have hfit_p : numRounds * (start + (off + k) / rateBytes + 1) ≤ spec.geometry.height := by
      unfold numRounds at *; omega
    have hps := permSrcAt_pos_of_checkHashSpec hchk hpos hp
    have hs := hslice.2 k (by simp [expandRun, hk])
    simp only [expandRun, List.getElem_map, List.getElem_range] at hs
    rw [hs] at hps
    exact carried_byte_eq h hp hfit_p (Nat.mod_lt _ (by decide)) (by omega) hps
  refine ⟨fun k hk => (heach k hk).1, ?_⟩
  intro k hk
  simp only [bytesList_length] at hk
  rw [bytesList_getElem _ _ _ hk]
  exact (heach k hk).2

theorem MsgBytesAgree_gatedSlice {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {start off cOff g len : Nat} {msgSrcs : List ByteSrc}
    (hchk : checkHashSpec spec start msgSrcs = true)
    (hc_fit : cOff + len ≤ spec.geometry.carried)
    (hg_fit : g < spec.geometry.carried)
    (hslice : SliceAt msgSrcs off (expandRun (.gatedRun cOff g len)))
    (hg_bit : t 0 (carryBase + g) = 0 ∨ t 0 (carryBase + g) = 1) :
    (t 0 (carryBase + g) = 1 → ∀ k < len, t 0 (carryBase + (cOff + k)) < 256) ∧
    MsgBytesAgree t start off
      (bytesList (fun k => if t 0 (carryBase + g) = 0 then 0 else t 0 (carryBase + (cOff + k))) len) := by
  have hbound := hslice.1
  simp only [expandRun_length_gated] at hbound
  have heach : ∀ k < len,
      (t 0 (carryBase + g) = 0 →
        blockByte t (firstRow (start + (off + k) / rateBytes)) ((off + k) % rateBytes) = 0) ∧
      (t 0 (carryBase + g) = 1 →
        t 0 (carryBase + (cOff + k)) < 256 ∧
        blockByte t (firstRow (start + (off + k) / rateBytes)) ((off + k) % rateBytes) =
          t 0 (carryBase + (cOff + k))) := by
    intro k hk
    have hpos : off + k < msgSrcs.length := by omega
    have hr : rateBytes = 136 := rfl
    have hn : (off + k) / rateBytes < numPadBlocks msgSrcs.length := by unfold numPadBlocks; rw [hr] at *; omega
    obtain ⟨hlen, hfit, _, _⟩ := checkHashSpec_extract hchk
    have hp : start + (off + k) / rateBytes < spec.perms.length := by omega
    have hfit_p : numRounds * (start + (off + k) / rateBytes + 1) ≤ spec.geometry.height := by
      unfold numRounds at *; omega
    have hps := permSrcAt_pos_of_checkHashSpec hchk hpos hp
    have hs := hslice.2 k (by simp [expandRun, hk])
    simp only [expandRun, List.getElem_map, List.getElem_range] at hs
    rw [hs] at hps
    exact gated_byte_eq h hp hfit_p (Nat.mod_lt _ (by decide)) (by omega) hg_fit hps
  refine ⟨fun hg1 k hk => ((heach k hk).2 hg1).1, ?_⟩
  intro k hk
  simp only [bytesList_length] at hk
  rw [bytesList_getElem _ _ _ hk]
  rcases hg_bit with hg0 | hg1
  · simp only [hg0, ↓reduceIte]; exact (heach k hk).1 hg0
  · simp only [hg1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact ((heach k hk).2 hg1).2

theorem MsgBytesAgree_prev {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {start off : Nat} {prevDigest : Digest32}
    (hp : start < spec.perms.length)
    (hfit : numRounds * (start + 1) ≤ spec.geometry.height)
    (hoff : off + 32 ≤ rateBytes)
    (hprev : (spec.perms[start]'hp).prevAt = some off)
    (hdig : ∀ i < 32, squeezeDigest (outLimb t (lastRow (start - 1))) i = prevDigest i) :
    MsgBytesAgree t start off (bytesList prevDigest 32) := by
  have hlink := (prev_link_extract h hp hfit hoff hprev).2
  intro k hk
  simp only [bytesList_length] at hk
  rw [bytesList_getElem _ _ _ hk]
  have hlt : off + k < rateBytes := by omega
  rw [Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mod_eq_of_lt hlt]
  rw [hlink k hk, hdig k hk]

def readTraceSlice (t : Trace) (start off : Nat) (k : Nat) : Nat :=
  blockByte t (firstRow (start + (off + k) / rateBytes)) ((off + k) % rateBytes)

theorem MsgBytesAgree_free (t : Trace) (start off len : Nat) :
    MsgBytesAgree t start off (bytesList (readTraceSlice t start off) len) := by
  intro k hk
  simp only [bytesList_length] at hk
  rw [bytesList_getElem _ _ _ hk]
  rfl

-- Split a `MsgBytesAgree` of `bytesList f (a + b)` into two pieces if needed.
theorem bytesList_split (f : Nat → Nat) (a b : Nat) :
    bytesList f (a + b) = bytesList f a ++ bytesList (fun k => f (a + k)) b := by
  apply List.ext_getElem (by simp [bytesList])
  intro k hk _
  simp only [bytesList_length] at hk
  rw [bytesList_getElem _ _ _ hk]
  by_cases hka : k < a
  · rw [List.getElem_append_left (by simp [bytesList, hka]), bytesList_getElem _ _ _ hka]
  · rw [List.getElem_append_right (by simp [bytesList]; omega)]
    simp only [bytesList_length]
    rw [bytesList_getElem _ _ _ (by omega)]
    congr 1; omega

-- Master O(N) schedule-driven hash extraction theorem.
theorem hash_from_spec {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {start : Nat} {msgSrcs : List ByteSrc} {msg : List Nat}
    (hchk : checkHashSpec spec start msgSrcs = true)
    (hlen : msg.length = msgSrcs.length)
    (hagree : MsgBytesAgree t start 0 msg) :
    (∀ i < 32, squeezeDigest (outLimb t (lastRow (start + numPadBlocks msg.length - 1))) i = keccak256 msg i) ∧
    (∀ j < 16, outLimb t (lastRow (start + numPadBlocks msg.length - 1)) j =
      pairLE (keccak256 msg (2 * j)) (keccak256 msg (2 * j + 1))) := by
  obtain ⟨hplen, hpfit, hall, _⟩ := checkHashSpec_extract hchk
  have hnb : numPadBlocks msg.length = numPadBlocks msgSrcs.length := by rw [hlen]
  have hnb_pos : 0 < numPadBlocks msgSrcs.length := Nat.succ_pos _
  have hfirst : (spec.perms[start]'(by omega)).first = true := by
    have h0 := (hall 0 hnb_pos).1
    simpa using h0
  have hcont : ∀ n, 1 ≤ n → (hn : n < numPadBlocks msg.length) →
      (spec.perms[start + n]'(by omega)).first = false := by
    intro n h1 hn
    have hn' : n < numPadBlocks msgSrcs.length := by omega
    have h0 := (hall n hn').1
    have hne : (n == 0) = false := by
      cases n with
      | zero => omega
      | succ _ => rfl
    rw [hne] at h0
    exact h0
  have hblocks : ∀ n < numPadBlocks msg.length, ∀ i < rateBytes,
      blockByte t (firstRow (start + n)) i = padByteAt msg (n * rateBytes + i) := by
    intro n hn i hi
    have hn' : n < numPadBlocks msgSrcs.length := by omega
    by_cases hlt : n * rateBytes + i < msg.length
    · have hdiv : (n * rateBytes + i) / rateBytes = n := by
        rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hi, Nat.add_zero]
      have hmod : (n * rateBytes + i) % rateBytes = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have ha := hagree (n * rateBytes + i) hlt
      simp only [Nat.zero_add, hdiv, hmod] at ha
      unfold padByteAt
      rw [dif_pos hlt]
      exact ha
    · have hlt' : ¬(n * rateBytes + i < msgSrcs.length) := by omega
      have hp : start + n < spec.perms.length := by omega
      have hps := permSrcAt_of_checkHashSpec hchk hn' hi hp
      rw [dif_neg hlt'] at hps
      have hby := h.byteSources (start + n) hp i hi
      rw [hps] at hby
      dsimp only [] at hby
      unfold padByteAt
      rw [dif_neg hlt, hby, hlen]
  exact scheduled_hash_extract h (by rw [hnb]; exact hpfit) (by rw [hnb]; exact hplen) hfirst hcont hblocks

-- Fast O(depth) Merkle chain checker comparing exact `runs` directly!
def merklePadBytes (tagLen : Nat) : List Nat :=
  let padLen := rateBytes - (tagLen + 65)
  (List.range padLen).map (fun k =>
    if k = 0 then 0x01 else if k + 1 = padLen then 0x80 else 0)

def checkMerkleSpec (spec : StatementSpec) (p0 depth : Nat) (tag : List Nat) : Bool :=
  let pad := merklePadBytes tag.length
  decide (p0 + depth ≤ spec.perms.length) &&
  decide (numRounds * (p0 + depth) ≤ spec.geometry.height) &&
  decide (tag.length + 1 + 64 + 1 < rateBytes) &&
  (List.range depth).all (fun l =>
    match spec.perms[p0 + l]? with
    | some perm =>
        perm.first &&
        (perm.nodeAt == some (tag.length + 1)) &&
        (perm.runs == [.constRun (tag ++ [l]), .nodeRun 0 64, .constRun pad])
    | none => false)

theorem merkleChain_from_spec {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p0 depth : Nat} {tag : List Nat} {leaf : Digest32}
    (hchk : checkMerkleSpec spec p0 depth tag = true)
    (hleaf : ∀ i < 32, squeezeDigest (outLimb t (lastRow (p0 - 1))) i = leaf i) :
    ∀ i < 32,
      squeezeDigest (outLimb t (lastRow (p0 + depth - 1))) i =
        merkleRoot tag leaf (extractMerklePos t p0 depth) (extractMerkleSib t p0 (tag.length + 1)) depth i := by
  unfold checkMerkleSpec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨⟨hlen, hfit⟩, htag⟩, hall⟩ := hchk
  apply merkleChain_sound h htag hfit hlen hleaf
  intro l hl
  have hl' := hall l hl
  have hp : p0 + l < spec.perms.length := by omega
  rw [List.getElem?_eq_getElem hp] at hl'
  simp only [Bool.and_eq_true, beq_iff_eq] at hl'
  obtain ⟨⟨hfirst, hnodeAt⟩, hruns⟩ := hl'
  refine ⟨hfirst, hnodeAt, ?_, ?_, ?_⟩
  · intro k hk
    unfold permSrcAt
    rw [hruns]
    simp only [expandRuns, expandRun, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlt1 : k < ((tag ++ [l]).map ByteSrc.const).length := by simp; omega
    rw [List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1, Option.getD_some,
        List.getElem_map, List.getElem_append_left hk]
  · unfold permSrcAt
    rw [hruns]
    simp only [expandRuns, expandRun, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlt1 : tag.length < ((tag ++ [l]).map ByteSrc.const).length := by simp
    rw [List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1, Option.getD_some,
        List.getElem_map, List.getElem_append_right (Nat.le_refl _)]
    simp
  · intro i hi1 hi2
    unfold permSrcAt
    rw [hruns]
    simp only [expandRuns, expandRun, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen1 : ((tag ++ [l]).map ByteSrc.const).length = tag.length + 1 := by simp
    have hlen2 : ((List.range 64).map (fun k => ByteSrc.node (0 + k))).length = 64 := by simp
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have hk_lt : i - (tag.length + 1) - 64 < rateBytes - (tag.length + 65) := by omega
    simp only [hlen1, hlen2, merklePadBytes, List.getElem?_map, List.getElem?_range hk_lt,
               Option.map_some, Option.getD_some]
    have hc1 : (i - (tag.length + 1) - 64 = 0) ↔ (i = tag.length + 65) := by omega
    have hc2 : (i - (tag.length + 1) - 64 + 1 = rateBytes - (tag.length + 65)) ↔ (i + 1 = rateBytes) := by omega
    simp only [hc1, hc2]

-- Public constant / zero-carried / limb-tie helpers.
theorem publicConst_of_mem {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {k v : Nat} (hmem : spec.publicConsts.contains (k, v) = true) :
    pv k = v :=
  h.pubConsts (k, v) (List.contains_iff_mem.mp hmem)

theorem zeroCarried_of_mem {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {c : Nat} (hmem : spec.zeroCarried.contains c = true) :
    t 0 (carryBase + c) = 0 :=
  h.zeroCarried c (List.contains_iff_mem.mp hmem)

theorem limbTie_of_mem {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p : Nat} {tie : LimbTie}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hhi : tie.hi < rateBytes) (hlo : tie.lo < rateBytes) (hc : tie.col < spec.geometry.carried)
    (hmem : (spec.perms[p]'hp).limbTies.contains tie = true) :
    t 0 (carryBase + tie.col) =
      blockByte t (firstRow p) tie.hi * 256 + blockByte t (firstRow p) tie.lo :=
  limbTie_extract h hp hfit hhi hlo hc (List.contains_iff_mem.mp hmem)

-- Amount-word helpers for coin commitments.
def amountWordFromPerm (t : Trace) (p : Nat) : Nat → Nat :=
  fun i => if i < 20 then 0 else blockByte t (firstRow p) (59 + i)

theorem amountWordFromPerm_valid {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p : Nat} (hfit : numRounds * (p + 1) ≤ spec.geometry.height) :
    validAmountWord (amountWordFromPerm t p) := by
  have hr : firstRow p < spec.geometry.height := by unfold firstRow numRounds at *; omega
  refine ⟨fun i hi => by simp [amountWordFromPerm, hi], fun i hi => ?_⟩
  unfold amountWordFromPerm
  split
  · decide
  · exact blockByte_lt h.bitsDir hr (by unfold rateBytes; omega)

theorem amountWordFromPerm_bytesList (t : Trace) (p : Nat) :
    bytesList (amountWordFromPerm t p) 32 =
      List.replicate 20 0 ++ bytesList (readTraceSlice t p 79) 12 := by
  apply List.ext_getElem (by simp [bytesList])
  intro k hk _
  simp only [bytesList_length] at hk
  rw [bytesList_getElem _ _ _ hk]
  unfold amountWordFromPerm
  by_cases h20 : k < 20
  · simp only [h20, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · simp only [h20, ↓reduceIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [bytesList_getElem _ _ _ (by omega)]
    unfold readTraceSlice
    have hlt : 79 + (k - 20) < rateBytes := by unfold rateBytes; omega
    have heq : 79 + (k - 20) = 59 + k := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mod_eq_of_lt hlt, heq]

theorem amountWordFromPerm_limb_eq {spec : StatementSpec} {t : Trace} {pv : Nat → Nat}
    (h : FullTraceSat spec t pv) {p cBase : Nat}
    (hp : p < spec.perms.length)
    (hfit : numRounds * (p + 1) ≤ spec.geometry.height)
    (hc_fit : cBase + 6 ≤ spec.geometry.carried)
    (hties : ∀ j < 6, (spec.perms[p]'hp).limbTies.contains ⟨cBase + j, 89 - 2 * j, 90 - 2 * j⟩ = true) :
    ∀ j < 6, t 0 (carryBase + cBase + j) = amountLimb (amountWordFromPerm t p) j := by
  intro j hj
  have htie := limbTie_of_mem h hp hfit (by unfold rateBytes; dsimp only []; omega)
    (by unfold rateBytes; dsimp only []; omega) (by dsimp only []; omega) (hties j hj)
  rw [show carryBase + cBase + j = carryBase + (cBase + j) by omega, htie]
  unfold amountLimb amountWordFromPerm
  have h1 : ¬(30 - 2 * j < 20) := by omega
  have h2 : ¬(31 - 2 * j < 20) := by omega
  have e1 : 59 + (30 - 2 * j) = 89 - 2 * j := by omega
  have e2 : 59 + (31 - 2 * j) = 90 - 2 * j := by omega
  simp only [h1, h2, ↓reduceIte, e1, e2]

-- =============================================================================
-- Unified L1–L6 Theorem for CoinRevealV2
-- =============================================================================

def coinV2_rinSrcs : List ByteSrc :=
  expandRun (.constRun (tagRevealPolicyV2 ++ List.replicate 12 0)) ++
  (expandRun (.freeRun 84) ++
  (expandRun (.carriedRun 135 32) ++
   expandRun (.freeRun 64)))

def coinV2_ovSrcs : List ByteSrc :=
  expandRun (.constRun tagPolicyOverrideV1) ++ expandRun (.freeRun 32)

def coinV2_fpInSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinFingerprintV2) ++
  (expandRun (.freeRun 32) ++
  (expandRun (.carriedRun 0 80) ++
  (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes)) ++
   expandRun (.gatedRun 103 102 32))))

def coinV2_commitInSrcs : List ByteSrc :=
  expandRun (.constRun (tagCoinCommitment ++ coinV2Tag)) ++
  (expandRun (.prevRun 0 32) ++
  (expandRun (.zeroRun 20) ++
   expandRun (.freeRun 12)))

def coinV2_markerSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinMarkerV2) ++ expandRun (.carriedRun 0 80)

def coinV2_fpRemSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinFingerprintV2) ++
  (expandRun (.freeRun 112) ++
  (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes)) ++
   expandRun (.freeRun 32)))

def coinV2_commitRemSrcs : List ByteSrc := coinV2_commitInSrcs

def coinV2_bindingSrcs : List ByteSrc :=
  expandRun (.constRun tagCoinRevealBindingV2) ++ expandRun (.publicRun 0 623)

-- Kernel-checked O(N) schedule alignment theorems for CoinRevealV2.
theorem coinV2_rin_checked : checkHashSpec coinRevealV2Spec 0 coinV2_rinSrcs = true := by decide
theorem coinV2_ov_checked : checkHashSpec coinRevealV2Spec 2 coinV2_ovSrcs = true := by decide
theorem coinV2_fpIn_checked : checkHashSpec coinRevealV2Spec 3 coinV2_fpInSrcs = true := by decide
theorem coinV2_commitIn_checked : checkHashSpec coinRevealV2Spec 5 coinV2_commitInSrcs = true := by decide
theorem coinV2_merkle_checked : checkMerkleSpec coinRevealV2Spec 6 32 tagCoinTreeNode = true := by decide
theorem coinV2_marker_checked : checkHashSpec coinRevealV2Spec 38 coinV2_markerSrcs = true := by decide
theorem coinV2_fpRem_checked : checkHashSpec coinRevealV2Spec 39 coinV2_fpRemSrcs = true := by decide
theorem coinV2_commitRem_checked : checkHashSpec coinRevealV2Spec 41 coinV2_commitRemSrcs = true := by decide
theorem coinV2_binding_checked : checkHashSpec coinRevealV2Spec 42 coinV2_bindingSrcs = true := by decide

-- Single unified trace decoder for `CoinRevealV2`.
structure CoinRevealV2Witness where
  u : Nat → Nat
  r : Nat → Nat
  b : Nat → Nat
  salt : Nat → Nat
  vWord : Nat → Nat
  pos : Nat
  sibs : Nat → Digest32
  u' : Nat → Nat
  r' : Nat → Nat
  b' : Nat → Nat
  salt' : Nat → Nat
  rule' : Nat → Nat
  remWord : Nat → Nat
  useOverride : Nat
  policyAddr : Nat → Nat
  policyCodehash : Nat → Nat
  paramsHash : Nat → Nat
  overrideHash : Nat → Nat
  actionTag : Nat → Nat
  actionSalt : Nat → Nat
  overrideSecret : Nat → Nat
  effectiveRule : Nat → Nat

def decodeCoinRevealV2 (t : Trace) : CoinRevealV2Witness where
  u := readTraceSlice t 3 26
  r := fun i => t 0 (carryBase + i)
  b := fun i => t 0 (carryBase + 32 + i)
  salt := fun i => t 0 (carryBase + 64 + i)
  vWord := amountWordFromPerm t 5
  pos := extractMerklePos t 6 32
  sibs := extractMerkleSib t 6 25
  u' := readTraceSlice t 39 26
  r' := readTraceSlice t 39 58
  b' := readTraceSlice t 39 90
  salt' := readTraceSlice t 39 122
  rule' := readTraceSlice t 39 172
  remWord := amountWordFromPerm t 41
  useOverride := t 0 (carryBase + 102)
  policyAddr := readTraceSlice t 0 35
  policyCodehash := readTraceSlice t 0 55
  paramsHash := readTraceSlice t 0 87
  overrideHash := fun i => t 0 (carryBase + 135 + i)
  actionTag := readTraceSlice t 0 151
  actionSalt := readTraceSlice t 0 183
  overrideSecret := readTraceSlice t 2 25
  effectiveRule := fun i => if t 0 (carryBase + 102) = 0 then 0 else t 0 (carryBase + 103 + i)

-- Helper: `bytesList r 32 ++ bytesList b 32 ++ bytesList salt 16 = bytesList (fun k => t 0 (carryBase + k)) 80`.
theorem rbs_bytesList (t : Trace) :
    bytesList (fun i => t 0 (carryBase + i)) 32 ++
    bytesList (fun i => t 0 (carryBase + 32 + i)) 32 ++
    bytesList (fun i => t 0 (carryBase + 64 + i)) 16 =
    bytesList (fun k => t 0 (carryBase + (0 + k))) 80 := by
  have h1 := bytesList_split (fun k => t 0 (carryBase + k)) 32 48
  have h2 := bytesList_split (fun k => t 0 (carryBase + (32 + k))) 32 16
  have h0 : bytesList (fun k => t 0 (carryBase + (0 + k))) 80 =
      bytesList (fun k => t 0 (carryBase + k)) (32 + 48) :=
    bytesList_congr (fun k _ => by rw [Nat.zero_add])
  rw [h0, h1, show (48 : Nat) = 32 + 16 from rfl, h2]
  simp only [List.append_assoc]
  rw [show bytesList (fun i => t 0 (carryBase + 32 + i)) 32 =
        bytesList (fun k => t 0 (carryBase + (32 + k))) 32 from
        bytesList_congr (fun k _ => by rw [Nat.add_assoc]),
      show bytesList (fun i => t 0 (carryBase + 64 + i)) 16 =
        bytesList (fun k => t 0 (carryBase + (32 + (32 + k)))) 16 from
        bytesList_congr (fun k _ => by rw [show carryBase + 64 + k = carryBase + (32 + (32 + k)) by omega])]

private theorem coinV2_pubConsts_check :
    coinRevealV2Spec.publicConsts.contains (42, stmtCoinReveal) = true ∧
    coinRevealV2Spec.publicConsts.contains (43, stmtVersion2) = true ∧
    coinRevealV2Spec.publicConsts.contains (44, 2) = true ∧
    coinRevealV2Spec.publicConsts.contains (45, 1) = true ∧
    coinRevealV2Spec.publicConsts.contains (46, purposeSpend) = true ∧
    (∀ i < 20, coinRevealV2Spec.publicConsts.contains (163 + i, 0) = true) ∧
    (∀ i < 20, coinRevealV2Spec.publicConsts.contains (195 + i, 0) = true) := by
  decide

private theorem coinV2_limbTies_check :
    (∀ j < 6, (coinRevealV2Spec.perms[5]'(by decide)).limbTies.contains ⟨80 + j, 89 - 2 * j, 90 - 2 * j⟩ = true) ∧
    (∀ j < 6, (coinRevealV2Spec.perms[41]'(by decide)).limbTies.contains ⟨86 + j, 89 - 2 * j, 90 - 2 * j⟩ = true) := by
  decide

-- Unified L1–L6 Theorem for CoinRevealV2 over independently supplied `fields : Fin 623 → Nat`
-- and `digest : Fin 32 → Nat` on a full-height 2,048-row satisfying trace.
theorem coinRevealV2_L1_L6
    {t : Trace} {fields : Fin 623 → Nat} {digest : Fin 32 → Nat}
    (h : FullTraceSat coinRevealV2Spec t (appendPublic fields digest)) :
    let w := decodeCoinRevealV2 t
    let pv := appendPublic fields digest
    let outWord := fun i => pv (163 + i)
    let feeWord := fun i => pv (195 + i)
    let inFp := keccak256 (coinFingerprintInput w.u w.r w.b w.salt w.effectiveRule)
    let inCommit := keccak256 (coinCommitmentInput inFp w.vWord)
    let remFp := keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' w.rule')
    let remCommit := keccak256 (coinCommitmentInput remFp w.remWord)
    -- L1: Input opening
    (validAmountWord w.vWord ∧ amount96 w.vWord < 2 ^ 96 ∧
      (∀ i < 32, squeezeDigest (outLimb t (lastRow 4)) i = inFp i) ∧
      (∀ i < 32, squeezeDigest (outLimb t (lastRow 5)) i = inCommit i)) ∧
    -- L2: 32-level ordered Merkle path to public root
    (w.pos < 2 ^ 32 ∧
      ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagCoinTreeNode inCommit w.pos w.sibs 32 i) ∧
    -- L3: Public marker bound to same (r, b, salt)
    (∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = keccak256 (coinMarkerInput w.r w.b w.salt) i) ∧
    -- L4: Remainder opening + 96-bit natural-number conservation
    (validAmountWord w.remWord ∧ amount96 w.remWord < 2 ^ 96 ∧
      (∀ (i : Nat) (hi : i < 32), fields ⟨111 + i, by omega⟩ = remCommit i) ∧
      amount96 outWord < 2 ^ 96 ∧ amount96 feeWord < 2 ^ 96 ∧
      amount96 w.vWord = amount96 outWord + amount96 w.remWord + amount96 feeWord) ∧
    -- L5: Fixed discriminator bytes + 623-byte binding digest
    (fields ⟨42, by decide⟩ = stmtCoinReveal ∧
      fields ⟨43, by decide⟩ = stmtVersion2 ∧
      fields ⟨44, by decide⟩ = 2 ∧
      fields ⟨45, by decide⟩ = 1 ∧
      fields ⟨46, by decide⟩ = purposeSpend ∧
      (∀ (i : Nat) (hi : i < 20), fields ⟨163 + i, by omega⟩ = 0) ∧
      (∀ (i : Nat) (hi : i < 20), fields ⟨195 + i, by omega⟩ = 0) ∧
      ∀ (i : Nat) (hi : i < 32), digest ⟨i, by omega⟩ = keccak256 (bindingInput tagCoinRevealBindingV2 (extendFin fields) 623) i) ∧
    -- L6: Rule switch (plain zero-rule vs. override nonzero hash + preimage)
    ((w.useOverride = 0 ∨ w.useOverride = 1) ∧
      (w.useOverride = 0 → ∀ i < 32, w.effectiveRule i = 0) ∧
      (w.useOverride = 1 →
        (∀ i < 32, w.effectiveRule i =
          keccak256 (revealPolicyInput w.policyAddr w.policyCodehash w.paramsHash
            w.overrideHash w.actionTag w.actionSalt) i) ∧
        (∃ i < 32, w.overrideHash i ≠ 0) ∧
        (∀ i < 32, w.overrideHash i = keccak256 (policyOverrideInput w.overrideSecret) i))) := by
  let w := decodeCoinRevealV2 t
  let pv := appendPublic fields digest
  -- Step 1: RIN hash (perms 0..1) + carried bound on overrideHash (`135..166`)
  have hrin_sl_tag : SliceAt coinV2_rinSrcs 0 (expandRun (.constRun (tagRevealPolicyV2 ++ List.replicate 12 0))) :=
    SliceAt_head _ _
  have hrin_sl_ov : SliceAt coinV2_rinSrcs 119 (expandRun (.carriedRun 135 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagRevealPolicyV2])
  have hrin_c := MsgBytesAgree_carriedSlice h coinV2_rin_checked (by decide) hrin_sl_ov
  have hov_bytes : ∀ k < 32, t 0 (carryBase + 135 + k) < 256 := by
    intro k hk; rw [show carryBase + 135 + k = carryBase + (135 + k) by omega]; exact hrin_c.1 k hk
  have hrin_msg : MsgBytesAgree t 0 0
      (revealPolicyInput w.policyAddr w.policyCodehash w.paramsHash w.overrideHash w.actionTag w.actionSalt) := by
    unfold revealPolicyInput
    have h1 := MsgBytesAgree_constSlice h coinV2_rin_checked hrin_sl_tag
    have h2 := MsgBytesAgree_free t 0 35 20
    have h3 := MsgBytesAgree_free t 0 55 32
    have h4 := MsgBytesAgree_free t 0 87 32
    have h5 : MsgBytesAgree t 0 119 (bytesList w.overrideHash 32) := by
      have hc := hrin_c.2
      rwa [show bytesList (fun k => t 0 (carryBase + (135 + k))) 32 = bytesList w.overrideHash 32 from
        bytesList_congr (fun k _ => by dsimp only [w, decodeCoinRevealV2]; rw [Nat.add_assoc])] at hc
    have h6 := MsgBytesAgree_free t 0 151 32
    have h7 := MsgBytesAgree_free t 0 183 32
    have hall := MsgBytesAgree_append
      (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append
        (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5) h6) h7
    simpa only [List.append_assoc, List.length_append, bytesList_length, List.length_replicate] using hall
  have hrin_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 1)) i =
      keccak256 (revealPolicyInput w.policyAddr w.policyCodehash w.paramsHash
        w.overrideHash w.actionTag w.actionSalt) i := by
    have hh := (hash_from_spec h coinV2_rin_checked
      (by simp [revealPolicyInput, bytesList, coinV2_rinSrcs, expandRun, tagRevealPolicyV2]) hrin_msg).1
    have hlen : numPadBlocks (revealPolicyInput w.policyAddr w.policyCodehash w.paramsHash
        w.overrideHash w.actionTag w.actionSalt).length = 2 := by
      simp [revealPolicyInput, bytesList, tagRevealPolicyV2, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Step 2: OV hash (perm 2)
  have hov_msg : MsgBytesAgree t 2 0 (policyOverrideInput w.overrideSecret) := by
    unfold policyOverrideInput
    exact MsgBytesAgree_append
      (MsgBytesAgree_constSlice h coinV2_ov_checked (SliceAt_head _ _))
      (MsgBytesAgree_free t 2 25 32)
  have hov_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 2)) i =
      keccak256 (policyOverrideInput w.overrideSecret) i := by
    have hh := (hash_from_spec h coinV2_ov_checked
      (by simp [policyOverrideInput, bytesList, coinV2_ovSrcs, expandRun, tagPolicyOverrideV1]) hov_msg).1
    have hlen : numPadBlocks (policyOverrideInput w.overrideSecret).length = 1 := by
      simp [policyOverrideInput, bytesList, tagPolicyOverrideV1, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Step 3: Switch extraction
  obtain ⟨hsw_bit, hsw_nz⟩ := switch_extract h (sw := ⟨102, 135, 32, 167⟩) rfl (by decide) (by decide) (by decide) hov_bytes
  -- Step 4: Input fingerprint F (perms 3..4)
  have hfp_sl_tag : SliceAt coinV2_fpInSrcs 0 (expandRun (.constRun tagCoinFingerprintV2)) := SliceAt_head _ _
  have hfp_sl_rbs : SliceAt coinV2_fpInSrcs 58 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagCoinFingerprintV2])
  have hfp_sl_mid : SliceAt coinV2_fpInSrcs 138 (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes))) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried, tagCoinFingerprintV2])
  have hfp_sl_rule : SliceAt coinV2_fpInSrcs 172 (expandRun (.gatedRun 103 102 32)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))))
      (by simp [expandRun_length_const, expandRun_length_free, expandRun_length_carried,
                tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes])
  have hfpIn_g := MsgBytesAgree_gatedSlice h coinV2_fpIn_checked (by decide) (by decide) hfp_sl_rule hsw_bit
  have hfpIn_msg : MsgBytesAgree t 3 0 (coinFingerprintInput w.u w.r w.b w.salt w.effectiveRule) := by
    unfold coinFingerprintInput
    have h1 := MsgBytesAgree_constSlice h coinV2_fpIn_checked hfp_sl_tag
    have h2 := MsgBytesAgree_free t 3 26 32
    have h3 : MsgBytesAgree t 3 58 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h coinV2_fpIn_checked (by decide) hfp_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    have h4 := MsgBytesAgree_constSlice h coinV2_fpIn_checked hfp_sl_mid
    have h5 : MsgBytesAgree t 3 172 (bytesList w.effectiveRule 32) := by
      have hg := hfpIn_g.2
      rwa [show bytesList (fun k => if t 0 (carryBase + 102) = 0 then 0 else t 0 (carryBase + (103 + k))) 32 =
          bytesList w.effectiveRule 32 from
        bytesList_congr (fun k _ => by dsimp only [w, decodeCoinRevealV2]; rw [Nat.add_assoc])] at hg
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hfpIn_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 4)) i =
      keccak256 (coinFingerprintInput w.u w.r w.b w.salt w.effectiveRule) i := by
    have hh := (hash_from_spec h coinV2_fpIn_checked
      (by simp [coinFingerprintInput, bytesList, coinV2_fpInSrcs, expandRun, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes]) hfpIn_msg).1
    have hlen : numPadBlocks (coinFingerprintInput w.u w.r w.b w.salt w.effectiveRule).length = 2 := by
      simp [coinFingerprintInput, bytesList, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Step 5: Input commitment C (perm 5)
  let inFp := keccak256 (coinFingerprintInput w.u w.r w.b w.salt w.effectiveRule)
  have hcIn_sl_tag : SliceAt coinV2_commitInSrcs 0 (expandRun (.constRun (tagCoinCommitment ++ coinV2Tag))) := SliceAt_head _ _
  have hcIn_sl_z20 : SliceAt coinV2_commitInSrcs 59 (expandRun (.zeroRun 20)) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_prev, tagCoinCommitment, coinV2Tag])
  have hcommitIn_msg : MsgBytesAgree t 5 0 (coinCommitmentInput inFp w.vWord) := by
    unfold coinCommitmentInput
    have h1 := MsgBytesAgree_constSlice h coinV2_commitIn_checked hcIn_sl_tag
    have h2 := MsgBytesAgree_prev h (start := 5) (off := 27) (by decide) (by decide) (by decide) rfl hfpIn_hash
    have h3 := MsgBytesAgree_zeroSlice h coinV2_commitIn_checked hcIn_sl_z20
    have h4 := MsgBytesAgree_free t 5 79 12
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4
    rw [show bytesList w.vWord 32 = List.replicate 20 0 ++ bytesList (readTraceSlice t 5 79) 12 from
      amountWordFromPerm_bytesList t 5]
    simpa only [List.append_assoc, List.length_append, bytesList_length, List.length_replicate] using hall
  have hcommitIn_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 5)) i =
      keccak256 (coinCommitmentInput inFp w.vWord) i := by
    have hh := (hash_from_spec h coinV2_commitIn_checked
      (by simp [coinCommitmentInput, bytesList, coinV2_commitInSrcs, expandRun, tagCoinCommitment, coinV2Tag]) hcommitIn_msg).1
    have hlen : numPadBlocks (coinCommitmentInput inFp w.vWord).length = 1 := by
      simp [coinCommitmentInput, bytesList, tagCoinCommitment, coinV2Tag, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  -- Step 6: L2 — 32-level Merkle path (perms 6..37)
  let inCommit := keccak256 (coinCommitmentInput inFp w.vWord)
  have hmerkle := merkleChain_from_spec h coinV2_merkle_checked hcommitIn_hash
  have hroot_out := public_output_extract h (p := 37) (dst := 47) (by decide) (by decide) (by decide) rfl
  have hL2_root : ∀ (i : Nat) (hi : i < 32), fields ⟨47 + i, by omega⟩ = merkleRoot tagCoinTreeNode inCommit w.pos w.sibs 32 i := by
    intro i hi
    rw [← appendPublic_left fields digest (k := 47 + i) (by omega), hroot_out i hi]
    exact hmerkle i hi
  have hL2_pos : w.pos < 2 ^ 32 := by
    dsimp only [w, decodeCoinRevealV2, extractMerklePos]
    exact packBits_lt (fun l hl => dirBit_le_one h.bitsDir
      (by unfold firstRow numRounds; dsimp [coinRevealV2Spec, coinRevealV2Geometry]; omega))
  -- Step 7: L3 — Public marker (perm 38)
  have hm_sl_rbs : SliceAt coinV2_markerSrcs 21 (expandRun (.carriedRun 0 80)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagCoinMarkerV2])
  have hmarker_msg : MsgBytesAgree t 38 0 (coinMarkerInput w.r w.b w.salt) := by
    unfold coinMarkerInput
    have h1 := MsgBytesAgree_constSlice h coinV2_marker_checked (SliceAt_head _ _)
    have h2 : MsgBytesAgree t 38 21 (bytesList w.r 32 ++ bytesList w.b 32 ++ bytesList w.salt 16) := by
      have hc := (MsgBytesAgree_carriedSlice h coinV2_marker_checked (by decide) hm_sl_rbs).2
      rwa [← rbs_bytesList t] at hc
    have hall := MsgBytesAgree_append h1 h2
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hmarker_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 38)) i =
      keccak256 (coinMarkerInput w.r w.b w.salt) i := by
    have hh := (hash_from_spec h coinV2_marker_checked
      (by simp [coinMarkerInput, bytesList, coinV2_markerSrcs, expandRun, tagCoinMarkerV2]) hmarker_msg).1
    have hlen : numPadBlocks (coinMarkerInput w.r w.b w.salt).length = 1 := by
      simp [coinMarkerInput, bytesList, tagCoinMarkerV2, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hmarker_out := public_output_extract h (p := 38) (dst := 79) (by decide) (by decide) (by decide) rfl
  have hL3 : ∀ (i : Nat) (hi : i < 32), fields ⟨79 + i, by omega⟩ = keccak256 (coinMarkerInput w.r w.b w.salt) i := by
    intro i hi
    rw [← appendPublic_left fields digest (k := 79 + i) (by omega), hmarker_out i hi]
    exact hmarker_hash i hi
  -- Step 8: L4 — Remainder fingerprint F' (perms 39..40), commitment C' (perm 41), & conservation
  have hfpR_sl_mid : SliceAt coinV2_fpRemSrcs 138 (expandRun (.constRun (coinV2Tag ++ emptyRuleBytes))) :=
    SliceAt_at (SliceAt_skip (SliceAt_skip (SliceAt_head _ _)))
      (by simp [expandRun_length_const, expandRun_length_free, tagCoinFingerprintV2])
  have hfpRem_msg : MsgBytesAgree t 39 0 (coinFingerprintInput w.u' w.r' w.b' w.salt' w.rule') := by
    unfold coinFingerprintInput
    have h1 := MsgBytesAgree_constSlice h coinV2_fpRem_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_free t 39 26 32
    have h3 := MsgBytesAgree_free t 39 58 32
    have h4 := MsgBytesAgree_free t 39 90 32
    have h5 := MsgBytesAgree_free t 39 122 16
    have h6 := MsgBytesAgree_constSlice h coinV2_fpRem_checked hfpR_sl_mid
    have h7 := MsgBytesAgree_free t 39 172 32
    have hall := MsgBytesAgree_append
      (MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append
        (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4) h5) h6) h7
    simpa only [List.append_assoc, List.length_append, bytesList_length] using hall
  have hfpRem_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 40)) i =
      keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' w.rule') i := by
    have hh := (hash_from_spec h coinV2_fpRem_checked
      (by simp [coinFingerprintInput, bytesList, coinV2_fpRemSrcs, expandRun, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes]) hfpRem_msg).1
    have hlen : numPadBlocks (coinFingerprintInput w.u' w.r' w.b' w.salt' w.rule').length = 2 := by
      simp [coinFingerprintInput, bytesList, tagCoinFingerprintV2, coinV2Tag, emptyRuleBytes, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  let remFp := keccak256 (coinFingerprintInput w.u' w.r' w.b' w.salt' w.rule')
  have hcommitRem_msg : MsgBytesAgree t 41 0 (coinCommitmentInput remFp w.remWord) := by
    unfold coinCommitmentInput
    have h1 := MsgBytesAgree_constSlice h coinV2_commitRem_checked hcIn_sl_tag
    have h2 := MsgBytesAgree_prev h (start := 41) (off := 27) (by decide) (by decide) (by decide) rfl hfpRem_hash
    have h3 := MsgBytesAgree_zeroSlice h coinV2_commitRem_checked hcIn_sl_z20
    have h4 := MsgBytesAgree_free t 41 79 12
    have hall := MsgBytesAgree_append (MsgBytesAgree_append (MsgBytesAgree_append h1 h2) h3) h4
    rw [show bytesList w.remWord 32 = List.replicate 20 0 ++ bytesList (readTraceSlice t 41 79) 12 from
      amountWordFromPerm_bytesList t 41]
    simpa only [List.append_assoc, List.length_append, bytesList_length, List.length_replicate] using hall
  have hcommitRem_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 41)) i =
      keccak256 (coinCommitmentInput remFp w.remWord) i := by
    have hh := (hash_from_spec h coinV2_commitRem_checked
      (by simp [coinCommitmentInput, bytesList, coinV2_commitRemSrcs, coinV2_commitInSrcs, expandRun, tagCoinCommitment, coinV2Tag]) hcommitRem_msg).1
    have hlen : numPadBlocks (coinCommitmentInput remFp w.remWord).length = 1 := by
      simp [coinCommitmentInput, bytesList, tagCoinCommitment, coinV2Tag, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hrem_out := public_output_extract h (p := 41) (dst := 111) (by decide) (by decide) (by decide) rfl
  have hL4_rem : ∀ (i : Nat) (hi : i < 32), fields ⟨111 + i, by omega⟩ = keccak256 (coinCommitmentInput remFp w.remWord) i := by
    intro i hi
    rw [← appendPublic_left fields digest (k := 111 + i) (by omega), hrem_out i hi]
    exact hcommitRem_hash i hi
  -- Conservation
  have hv_valid : validAmountWord w.vWord := amountWordFromPerm_valid h (p := 5) (by decide)
  have hrem_valid : validAmountWord w.remWord := amountWordFromPerm_valid h (p := 41) (by decide)
  have hv_ties := amountWordFromPerm_limb_eq h (p := 5) (cBase := 80) (by decide) (by decide) (by decide) coinV2_limbTies_check.1
  have hrem_ties := amountWordFromPerm_limb_eq h (p := 41) (cBase := 86) (by decide) (by decide) (by decide) coinV2_limbTies_check.2
  have hout_z : ∀ i < 20, pv (163 + i) = 0 := fun i hi => publicConst_of_mem h (coinV2_pubConsts_check.2.2.2.2.2.1 i hi)
  have hfee_z : ∀ i < 20, pv (195 + i) = 0 := fun i hi => publicConst_of_mem h (coinV2_pubConsts_check.2.2.2.2.2.2 i hi)
  obtain ⟨hv_lt, hout_lt, hrem_lt, hfee_lt, hcons_eq⟩ :=
    conservation_extract h (cons := ⟨80, 86, 92, 163, 195⟩) rfl (by decide) (by decide)
      hv_valid hrem_valid hout_z hfee_z (by decide) (by decide) hv_ties hrem_ties
  -- Step 9: L5 — Public discriminators & 623-byte binding digest (perms 42..46)
  have hbind_sl_pub : SliceAt coinV2_bindingSrcs 29 (expandRun (.publicRun 0 623)) :=
    SliceAt_at (SliceAt_skip (SliceAt_head _ _))
      (by simp [expandRun_length_const, tagCoinRevealBindingV2])
  have hbind_msg : MsgBytesAgree t 42 0 (bindingInput tagCoinRevealBindingV2 (extendFin fields) 623) := by
    unfold bindingInput
    have h1 := MsgBytesAgree_constSlice h coinV2_binding_checked (SliceAt_head _ _)
    have h2 := MsgBytesAgree_pubSlice h coinV2_binding_checked hbind_sl_pub
    have h2' : MsgBytesAgree t 42 29 (bytesList (extendFin fields) 623) := by
      rwa [show bytesList (fun k => appendPublic fields digest (0 + k)) 623 = bytesList (extendFin fields) 623 from
        bytesList_congr (fun k hk => by rw [Nat.zero_add]; exact appendPublic_extendFin fields digest hk)] at h2
    have hall := MsgBytesAgree_append h1 h2'
    simpa only [List.length_append, bytesList_length] using hall
  have hbind_hash : ∀ i < 32, squeezeDigest (outLimb t (lastRow 46)) i =
      keccak256 (bindingInput tagCoinRevealBindingV2 (extendFin fields) 623) i := by
    have hh := (hash_from_spec h coinV2_binding_checked
      (by simp [bindingInput, bytesList, coinV2_bindingSrcs, expandRun, tagCoinRevealBindingV2]) hbind_msg).1
    have hlen : numPadBlocks (bindingInput tagCoinRevealBindingV2 (extendFin fields) 623).length = 5 := by
      simp [bindingInput, bytesList, tagCoinRevealBindingV2, numPadBlocks, rateBytes]
    rw [hlen] at hh; exact hh
  have hbind_out := public_output_extract h (p := 46) (dst := 623) (by decide) (by decide) (by decide) rfl
  have hL5_digest : ∀ (i : Nat) (hi : i < 32), digest ⟨i, by omega⟩ =
      keccak256 (bindingInput tagCoinRevealBindingV2 (extendFin fields) 623) i := by
    intro i hi
    rw [← appendPublic_right fields digest hi, hbind_out i hi]
    exact hbind_hash i hi
  -- Step 10: L6 — Rule switch
  have hL6_zero : w.useOverride = 0 → ∀ i < 32, w.effectiveRule i = 0 := by
    intro hz i _
    dsimp only [w, decodeCoinRevealV2] at hz ⊢
    simp [hz]
  have hL6_one : w.useOverride = 1 →
      (∀ i < 32, w.effectiveRule i =
        keccak256 (revealPolicyInput w.policyAddr w.policyCodehash w.paramsHash
          w.overrideHash w.actionTag w.actionSalt) i) ∧
      (∃ i < 32, w.overrideHash i ≠ 0) ∧
      (∀ i < 32, w.overrideHash i = keccak256 (policyOverrideInput w.overrideSecret) i) := by
    intro h1
    have hrin_bytes : ∀ i < 32, t 0 (carryBase + 103 + i) < 256 := by
      intro i hi
      rw [show carryBase + 103 + i = carryBase + (103 + i) by omega]
      exact hfpIn_g.1 h1 i hi
    have hrin_co := carried_output_extract h (p := 1) (co := ⟨103, none⟩) (by decide) (by decide) (by decide) rfl hrin_bytes trivial
    have hov_co := carried_output_extract h (p := 2) (co := ⟨135, some 102⟩) (by decide) (by decide) (by decide) rfl hov_bytes ⟨by decide, h1⟩
    refine ⟨?_, hsw_nz h1, ?_⟩
    · intro i hi
      rw [show w.effectiveRule i = t 0 (carryBase + 103 + i) from by
        dsimp only [w, decodeCoinRevealV2] at h1 ⊢
        simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]]
      rw [hrin_co i hi, hrin_hash i hi]
    · intro i hi
      rw [show w.overrideHash i = t 0 (carryBase + 135 + i) from rfl]
      rw [hov_co i hi, hov_hash i hi]
  refine ⟨⟨hv_valid, hv_lt, hfpIn_hash, hcommitIn_hash⟩,
          ⟨hL2_pos, hL2_root⟩,
          hL3,
          ⟨hrem_valid, hrem_lt, hL4_rem, hout_lt, hfee_lt, hcons_eq⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hL5_digest⟩,
          ⟨hsw_bit, hL6_zero, hL6_one⟩⟩
  · rw [← appendPublic_left fields digest (k := 42) (by decide)]
    exact publicConst_of_mem h coinV2_pubConsts_check.1
  · rw [← appendPublic_left fields digest (k := 43) (by decide)]
    exact publicConst_of_mem h coinV2_pubConsts_check.2.1
  · rw [← appendPublic_left fields digest (k := 44) (by decide)]
    exact publicConst_of_mem h coinV2_pubConsts_check.2.2.1
  · rw [← appendPublic_left fields digest (k := 45) (by decide)]
    exact publicConst_of_mem h coinV2_pubConsts_check.2.2.2.1
  · rw [← appendPublic_left fields digest (k := 46) (by decide)]
    exact publicConst_of_mem h coinV2_pubConsts_check.2.2.2.2.1
  · intro i hi
    rw [← appendPublic_left fields digest (k := 163 + i) (by omega)]
    exact hout_z i hi
  · intro i hi
    rw [← appendPublic_left fields digest (k := 195 + i) (by omega)]
    exact hfee_z i hi

end Ghost.Circuits

#print axioms Ghost.Circuits.hash_from_spec
#print axioms Ghost.Circuits.merkleChain_from_spec
#print axioms Ghost.Circuits.coinV2_rin_checked
#print axioms Ghost.Circuits.coinV2_ov_checked
#print axioms Ghost.Circuits.coinV2_fpIn_checked
#print axioms Ghost.Circuits.coinV2_commitIn_checked
#print axioms Ghost.Circuits.coinV2_merkle_checked
#print axioms Ghost.Circuits.coinV2_marker_checked
#print axioms Ghost.Circuits.coinV2_fpRem_checked
#print axioms Ghost.Circuits.coinV2_commitRem_checked
#print axioms Ghost.Circuits.coinV2_binding_checked
#print axioms Ghost.Circuits.coinRevealV2_L1_L6
