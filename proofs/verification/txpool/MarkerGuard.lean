import PoolCapacity

namespace Ghost.TxPool

/-- Marker namespace: coin reveals (`0x50`) and policy reveals (`0x53`) share
    `.coin`, while data reveals (`0x51`) occupy the disjoint `.data` set. -/
inductive MarkerKind where
  | coin
  | data
deriving DecidableEq, Repr

structure MarkerKey where
  kind : MarkerKind
  marker : Nat
deriving DecidableEq, Repr

structure ActionKey where
  marker : Nat
  nonce : Nat
deriving DecidableEq, Repr

def revealMarkerKind (txType : Nat) : Option MarkerKind :=
  if txType == ghostRevealTxType || txType == ghostPolicyRevealTxType then some .coin
  else if txType == ghostDataRevealTxType then some .data
  else none

structure MarkerReveal where
  hash : Nat
  txType : Nat
  key : MarkerKey
  size : Nat
  decodeOk : Bool
  rulesOk : Bool
  proofValid : Bool
deriving DecidableEq, Repr

structure HeldReveal where
  hash : Nat
  key : MarkerKey
  size : Nat
  proofVerified : Bool
deriving DecidableEq, Repr

structure HeldAction where
  hash : Nat
  akey : ActionKey
  size : Nat
  proofVerified : Bool
deriving DecidableEq, Repr

inductive MarkerOutcome where
  | admitted
  | alreadyKnown
  | decodeFailed
  | markerPending
  | spentCanonical
  | rulesFailed
  | poolFull
  | badProof
deriving DecidableEq, Repr

/-- Exact marker-and-action pool model matching `ghostpool.Pool.addReveal`
    and `addAction`:
    - `inFlight` tracks hashes currently undergoing proof verification (never
      reserving a `MarkerKey` or `ActionKey`).
    - `held` and `actions` store only proof-verified, unspent entries with
      unique keys and exact byte accounting. -/
structure MarkerPool where
  spentMarkers : MarkerKey → Bool
  held : List HeldReveal
  revealBytes : Nat
  inFlight : List Nat
  actions : List HeldAction
  actionBytes : Nat
  actionInFlight : List Nat

def markerPoolInit (spent : MarkerKey → Bool) : MarkerPool :=
  ⟨spent, [], 0, [], [], 0, []⟩

def hasMarker (s : MarkerPool) (k : MarkerKey) : Bool :=
  s.held.any (fun e => e.key == k)

def hasHeldHash (s : MarkerPool) (h : Nat) : Bool :=
  s.held.any (fun e => e.hash == h)

def hasActionKey (s : MarkerPool) (k : ActionKey) : Bool :=
  s.actions.any (fun e => e.akey == k)

def hasActionHash (s : MarkerPool) (h : Nat) : Bool :=
  s.actions.any (fun e => e.hash == h)

/-- Phase 1 of `addReveal` (under lock): dedupe by hash, check decode,
    held marker, canonical spent marker, cheap rules, and cap.
    Crucially, reserves ONLY `inFlight` by hash, NOT `held` or `key`. -/
def startReveal (s : MarkerPool) (r : MarkerReveal) : MarkerPool × MarkerOutcome :=
  if hasHeldHash s r.hash || s.inFlight.contains r.hash then
    (s, .alreadyKnown)
  else if !r.decodeOk then
    (s, .decodeFailed)
  else if hasMarker s r.key then
    (s, .markerPending)
  else if s.spentMarkers r.key then
    (s, .spentCanonical)
  else if !r.rulesOk then
    (s, .rulesFailed)
  else if s.held.length ≥ maxReveals || s.revealBytes + r.size > maxBytes then
    (s, .poolFull)
  else
    ({ s with inFlight := r.hash :: s.inFlight }, .admitted)

/-- Phase 2 of `addReveal` (after proof check outside lock, back under lock):
    always clears `inFlight`, checks proof result, rechecks `hasMarker` and caps,
    and inserts into `held` ONLY on verified proof + unheld marker + cap room. -/
def finishReveal (s : MarkerPool) (r : MarkerReveal) : MarkerPool × MarkerOutcome :=
  let s' := { s with inFlight := s.inFlight.filter (fun h => h != r.hash) }
  if !r.proofValid then
    (s', .badProof)
  else if s'.spentMarkers r.key then
    (s', .spentCanonical)
  else if hasHeldHash s' r.hash then
    (s', .alreadyKnown)
  else if hasMarker s' r.key then
    (s', .markerPending)
  else if s'.held.length ≥ maxReveals || s'.revealBytes + r.size > maxBytes then
    (s', .poolFull)
  else
    ({ s' with
       held := ⟨r.hash, r.key, r.size, true⟩ :: s'.held,
       revealBytes := s'.revealBytes + r.size }, .admitted)

/-- Full single-reveal admission (phase 1 followed by phase 2 if admitted to check). -/
def submitReveal (s : MarkerPool) (r : MarkerReveal) : MarkerPool × MarkerOutcome × Bool :=
  let (s1, out1) := startReveal s r
  match out1 with
  | .admitted =>
    let (s2, out2) := finishReveal s1 r
    (s2, out2, true) -- proof checker ran
  | other =>
    (s1, other, false) -- refused before proof verification

structure ActionCandidate where
  hash : Nat
  akey : ActionKey
  size : Nat
  rulesOk : Bool
  proofValid : Bool
deriving DecidableEq, Repr

def startAction (s : MarkerPool) (a : ActionCandidate) : MarkerPool × MarkerOutcome :=
  if hasActionHash s a.hash || s.actionInFlight.contains a.hash then
    (s, .alreadyKnown)
  else if hasActionKey s a.akey then
    (s, .markerPending)
  else if !a.rulesOk then
    (s, .rulesFailed)
  else if s.actions.length ≥ maxActions || s.actionBytes + a.size > maxActionBytes then
    (s, .poolFull)
  else
    ({ s with actionInFlight := a.hash :: s.actionInFlight }, .admitted)

def finishAction (s : MarkerPool) (a : ActionCandidate) : MarkerPool × MarkerOutcome :=
  let s' := { s with actionInFlight := s.actionInFlight.filter (fun h => h != a.hash) }
  if !a.proofValid then
    (s', .badProof)
  else if hasActionHash s' a.hash then
    (s', .alreadyKnown)
  else if hasActionKey s' a.akey then
    (s', .markerPending)
  else if s'.actions.length ≥ maxActions || s'.actionBytes + a.size > maxActionBytes then
    (s', .poolFull)
  else
    ({ s' with
       actions := ⟨a.hash, a.akey, a.size, true⟩ :: s'.actions,
       actionBytes := s'.actionBytes + a.size }, .admitted)

/-- Block reset: drops every held reveal whose marker is now spent in canonical
    state (plus any failing state recheck), and recomputes exact bytes. -/
def resetMarkers (s : MarkerPool) (newSpent : MarkerKey → Bool)
    (keepAction : HeldAction → Bool) : MarkerPool :=
  let held' := s.held.filter (fun e => !newSpent e.key)
  let actions' := s.actions.filter keepAction
  { s with
    spentMarkers := newSpent,
    held := held',
    revealBytes := sumBy (·.size) held',
    actions := actions',
    actionBytes := sumBy (·.size) actions' }

def MarkerPoolInv (s : MarkerPool) : Prop :=
  (s.held.map HeldReveal.key).Nodup ∧
  (s.held.map HeldReveal.hash).Nodup ∧
  s.held.length ≤ maxReveals ∧
  s.revealBytes = sumBy (·.size) s.held ∧
  s.revealBytes ≤ maxBytes ∧
  (∀ e ∈ s.held, e.proofVerified = true ∧ s.spentMarkers e.key = false) ∧
  (s.actions.map HeldAction.akey).Nodup ∧
  (s.actions.map HeldAction.hash).Nodup ∧
  s.actions.length ≤ maxActions ∧
  s.actionBytes = sumBy (·.size) s.actions ∧
  s.actionBytes ≤ maxActionBytes ∧
  (∀ a ∈ s.actions, a.proofVerified = true)

theorem markerPoolInitInv (spent : MarkerKey → Bool) :
    MarkerPoolInv (markerPoolInit spent) := by
  simp [MarkerPoolInv, markerPoolInit, sumBy]

theorem not_hasMarker_not_mem (s : MarkerPool) (k : MarkerKey)
    (h : hasMarker s k = false) : k ∉ s.held.map HeldReveal.key := by
  intro hm
  rw [List.mem_map] at hm
  rcases hm with ⟨e, he, hke⟩
  have hany : hasMarker s k = true := List.any_eq_true.mpr ⟨e, he, by simp [hke]⟩
  simp [h] at hany

theorem not_hasHeldHash_not_mem (s : MarkerPool) (h0 : Nat)
    (h : hasHeldHash s h0 = false) : h0 ∉ s.held.map HeldReveal.hash := by
  intro hm
  rw [List.mem_map] at hm
  rcases hm with ⟨e, he, hhe⟩
  have hany : hasHeldHash s h0 = true := List.any_eq_true.mpr ⟨e, he, by simp [hhe]⟩
  simp [h] at hany

theorem not_hasActionKey_not_mem (s : MarkerPool) (k : ActionKey)
    (h : hasActionKey s k = false) : k ∉ s.actions.map HeldAction.akey := by
  intro hm
  rw [List.mem_map] at hm
  rcases hm with ⟨e, he, hke⟩
  have hany : hasActionKey s k = true := List.any_eq_true.mpr ⟨e, he, by simp [hke]⟩
  simp [h] at hany

theorem not_hasActionHash_not_mem (s : MarkerPool) (h0 : Nat)
    (h : hasActionHash s h0 = false) : h0 ∉ s.actions.map HeldAction.hash := by
  intro hm
  rw [List.mem_map] at hm
  rcases hm with ⟨e, he, hhe⟩
  have hany : hasActionHash s h0 = true := List.any_eq_true.mpr ⟨e, he, by simp [hhe]⟩
  simp [h] at hany

/-- Starting a reveal check never mutates `held`, `revealBytes`, `actions`, or `actionBytes`. -/
theorem startRevealLeavesHeldUnchanged (s : MarkerPool) (r : MarkerReveal) :
    let s1 := (startReveal s r).1
    s1.held = s.held ∧ s1.revealBytes = s.revealBytes ∧
    s1.actions = s.actions ∧ s1.actionBytes = s.actionBytes ∧
    s1.spentMarkers = s.spentMarkers := by
  unfold startReveal
  repeat (first | split | exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- An unverified or invalid-proof reveal NEVER occupies a marker slot and leaves
    `held` and `revealBytes` unchanged. -/
theorem invalidRevealCannotOccupyMarker (s : MarkerPool) (r : MarkerReveal)
    (hbad : r.proofValid = false) :
    let res := submitReveal s r
    res.1.held = s.held ∧ res.1.revealBytes = s.revealBytes ∧
    res.2.1 ≠ .admitted := by
  unfold submitReveal
  have h1 := startRevealLeavesHeldUnchanged s r
  cases hst : startReveal s r with
  | mk s1 out1 =>
    simp only [hst] at h1 ⊢
    cases out1 <;> simp [finishReveal, hbad, h1.1, h1.2.1]

/-- Anti-squatting: even while an attacker's unverified reveal `bad` is in-flight
    for `key`, an honest reveal `good` with a distinct hash and valid proof for
    the SAME `key` still succeeds and claims `key`. -/
theorem unverifiedInFlightDoesNotBlockHonest (s : MarkerPool)
    (bad good : MarkerReveal)
    (hdiff : bad.hash ≠ good.hash)
    (hsameKey : bad.key = good.key)
    (hnotHeld : hasHeldHash s good.hash = false)
    (hnotInFlight : s.inFlight.contains good.hash = false)
    (hfree : hasMarker s good.key = false)
    (hunspent : s.spentMarkers good.key = false)
    (hdec : good.decodeOk = true)
    (hrules : good.rulesOk = true)
    (hproof : good.proofValid = true)
    (hroom : s.held.length < maxReveals ∧ s.revealBytes + good.size ≤ maxBytes) :
    let (s1, _) := startReveal s bad
    let (s2, out, checked) := submitReveal s1 good
    out = .admitted ∧ checked = true ∧ hasMarker s2 good.key = true ∧
    hasHeldHash s2 good.hash = true := by
  have h1 := startRevealLeavesHeldUnchanged s bad
  cases hsb : startReveal s bad with
  | mk s1 outb =>
    simp only [hsb] at h1 ⊢
    have hnotIF1 : s1.inFlight.contains good.hash = false := by
      unfold startReveal at hsb
      split at hsb
      · injection hsb with hs1 _; subst hs1; exact hnotInFlight
      · split at hsb
        · injection hsb with hs1 _; subst hs1; exact hnotInFlight
        · split at hsb
          · injection hsb with hs1 _; subst hs1; exact hnotInFlight
          · split at hsb
            · injection hsb with hs1 _; subst hs1; exact hnotInFlight
            · split at hsb
              · injection hsb with hs1 _; subst hs1; exact hnotInFlight
              · split at hsb
                · injection hsb with hs1 _; subst hs1; exact hnotInFlight
                · injection hsb with hs1 _; subst hs1
                  simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                  exact ⟨Ne.symm hdiff, hnotInFlight⟩
    have hheld1 : hasHeldHash s1 good.hash = false := by
      unfold hasHeldHash; rw [h1.1]; exact hnotHeld
    have hmk1 : hasMarker s1 good.key = false := by
      unfold hasMarker; rw [h1.1]; exact hfree
    have hsp1 : s1.spentMarkers good.key = false := by
      rw [h1.2.2.2.2]; exact hunspent
    have hlen1 : ¬ (s1.held.length ≥ maxReveals) := by rw [h1.1]; omega
    have hbyt1 : ¬ (s1.revealBytes + good.size > maxBytes) := by rw [h1.2.1]; omega
    have hstartGood : startReveal s1 good = ({ s1 with inFlight := good.hash :: s1.inFlight }, .admitted) := by
      unfold startReveal
      simp only [hheld1, hnotIF1, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hdec, Bool.not_true, hmk1, hsp1, hrules, hlen1, hbyt1, decide_false]
    unfold submitReveal
    rw [hstartGood]
    dsimp only
    unfold finishReveal
    have hheld1' : hasHeldHash { s1 with inFlight := (good.hash :: s1.inFlight).filter (fun h => h != good.hash) } good.hash = false := hheld1
    have hmk1' : hasMarker { s1 with inFlight := (good.hash :: s1.inFlight).filter (fun h => h != good.hash) } good.key = false := hmk1
    simp only [hproof, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp1, hheld1', hmk1',
      hlen1, hbyt1, decide_false, Bool.or_self]
    have _ := hsameKey
    refine ⟨trivial, trivial, ?_, ?_⟩
    · simp [hasMarker]
    · simp [hasHeldHash]

/-- A reveal for an already-spent canonical marker is rejected BEFORE proof
    verification, even if its proof is valid, leaving the pool unchanged. -/
theorem spentCanonicalMarkerRejected (s : MarkerPool) (r : MarkerReveal)
    (hnotHeld : hasHeldHash s r.hash = false)
    (hnotInFlight : s.inFlight.contains r.hash = false)
    (hdec : r.decodeOk = true)
    (hnotMk : hasMarker s r.key = false)
    (hspent : s.spentMarkers r.key = true) :
    submitReveal s r = (s, .spentCanonical, false) := by
  unfold submitReveal startReveal
  simp only [hnotHeld, hnotInFlight, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hdec, Bool.not_true, hnotMk, hspent]

/-- First-verified-wins: if a marker is already held by another reveal, a
    duplicate reveal for the same marker is refused with `.markerPending`
    before proof verification, leaving held count, bytes, and entries intact. -/
theorem duplicateMarkerFirstWins (s : MarkerPool) (r : MarkerReveal)
    (hnotHeld : hasHeldHash s r.hash = false)
    (hnotInFlight : s.inFlight.contains r.hash = false)
    (hdec : r.decodeOk = true)
    (hmk : hasMarker s r.key = true) :
    submitReveal s r = (s, .markerPending, false) := by
  unfold submitReveal startReveal
  simp only [hnotHeld, hnotInFlight, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hdec, Bool.not_true, hmk]

/-- Coin reveals (`0x50`) and policy reveals (`0x53`) share the `.coin` marker
    namespace, while data reveals (`0x51`) occupy the disjoint `.data` namespace. -/
theorem coinAndPolicyShareMarkerDomain :
    revealMarkerKind ghostRevealTxType = some .coin ∧
    revealMarkerKind ghostPolicyRevealTxType = some .coin ∧
    revealMarkerKind ghostDataRevealTxType = some .data ∧
    revealMarkerKind ghostRevealTxType ≠ revealMarkerKind ghostDataRevealTxType := by
  decide

/-- Starting an action check never mutates `held`, `revealBytes`, `actions`, or `actionBytes`. -/
theorem startActionLeavesHeldUnchanged (s : MarkerPool) (a : ActionCandidate) :
    let s1 := (startAction s a).1
    s1.held = s.held ∧ s1.revealBytes = s.revealBytes ∧
    s1.actions = s.actions ∧ s1.actionBytes = s.actionBytes ∧
    s1.spentMarkers = s.spentMarkers := by
  unfold startAction
  repeat (first | split | exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Anti-squatting for policy actions: an invalid action never reserves its
    `(marker, nonce)` key and leaves `actions` and `actionBytes` unchanged. -/
theorem invalidActionCannotSquat (s : MarkerPool) (a : ActionCandidate)
    (hbad : a.proofValid = false) :
    let (s1, out1) := startAction s a
    let (s2, out2) := match out1 with | .admitted => finishAction s1 a | o => (s1, o)
    s2.actions = s.actions ∧ s2.actionBytes = s.actionBytes ∧ out2 ≠ .admitted := by
  have h1 := startActionLeavesHeldUnchanged s a
  cases hs : startAction s a with
  | mk s1 out1 =>
    simp only [hs] at h1 ⊢
    cases out1 <;> simp [finishAction, hbad, h1.2.2.1, h1.2.2.2.1]

inductive MarkerOp where
  | startRev (r : MarkerReveal)
  | finishRev (r : MarkerReveal)
  | startAct (a : ActionCandidate)
  | finishAct (a : ActionCandidate)
  | reset (newSpent : MarkerKey → Bool) (keepAction : HeldAction → Bool)

def markerStep (s : MarkerPool) : MarkerOp → MarkerPool
  | .startRev r => (startReveal s r).1
  | .finishRev r => (finishReveal s r).1
  | .startAct a => (startAction s a).1
  | .finishAct a => (finishAction s a).1
  | .reset sp ka => resetMarkers s sp ka

theorem markerStepInv (s : MarkerPool) (inv : MarkerPoolInv s) (op : MarkerOp) :
    MarkerPoolInv (markerStep s op) := by
  rcases inv with ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
  cases op with
  | startRev r =>
    have h := startRevealLeavesHeldUnchanged s r
    unfold markerStep
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] <;> assumption
  | finishRev r =>
    unfold markerStep finishReveal
    dsimp only
    split
    · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
    · split
      · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
      · rename_i hsp
        split
        · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
        · rename_i hnhh
          split
          · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
          · rename_i hnmk
            split
            · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
            · rename_i hroom
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hroom
              have hnhhF : hasHeldHash s r.hash = false := Bool.eq_false_iff.mpr hnhh
              have hnmkF : hasMarker s r.key = false := Bool.eq_false_iff.mpr hnmk
              have hspF : s.spentMarkers r.key = false := Bool.eq_false_iff.mpr hsp
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hakNd, hahNd, hal, hasum, hab, hacts⟩
              · dsimp only; simp [not_hasMarker_not_mem s r.key hnmkF, hmkNd]
              · dsimp only; simp [not_hasHeldHash_not_mem s r.hash hnhhF, hhNd]
              · dsimp only; simp only [List.length_cons]; omega
              · dsimp only; simp [sumBy, hrsum, Nat.add_comm]
              · dsimp only; omega
              · intro e he
                dsimp only at he ⊢
                simp only [List.mem_cons] at he
                rcases he with rfl | hm
                · exact ⟨rfl, hspF⟩
                · exact hrevs e hm
  | startAct a =>
    have h := startActionLeavesHeldUnchanged s a
    unfold markerStep
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] <;> assumption
  | finishAct a =>
    unfold markerStep finishAction
    dsimp only
    split
    · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
    · split
      · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
      · rename_i hnhh
        split
        · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
        · rename_i hnak
          split
          · exact ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, hakNd, hahNd, hal, hasum, hab, hacts⟩
          · rename_i hroom
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hroom
            have hnhhF : hasActionHash s a.hash = false := Bool.eq_false_iff.mpr hnhh
            have hnakF : hasActionKey s a.akey = false := Bool.eq_false_iff.mpr hnak
            refine ⟨hmkNd, hhNd, hrl, hrsum, hrb, hrevs, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only; simp [not_hasActionKey_not_mem s a.akey hnakF, hakNd]
            · dsimp only; simp [not_hasActionHash_not_mem s a.hash hnhhF, hahNd]
            · dsimp only; simp only [List.length_cons]; omega
            · dsimp only; simp [sumBy, hasum, Nat.add_comm]
            · dsimp only; omega
            · intro e he
              dsimp only at he
              simp only [List.mem_cons] at he
              rcases he with rfl | hm
              · rfl
              · exact hacts e hm
  | reset newSpent keepA =>
    unfold markerStep resetMarkers
    dsimp only
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · exact List.Nodup.sublist (List.Sublist.map HeldReveal.key List.filter_sublist) hmkNd
    · exact List.Nodup.sublist (List.Sublist.map HeldReveal.hash List.filter_sublist) hhNd
    · exact Nat.le_trans (length_filter_le _ _) hrl
    · exact Nat.le_trans (sumBy_filter_le _ _ _) (hrsum ▸ hrb)
    · intro e he
      rw [List.mem_filter] at he
      have ⟨hpv, _⟩ := hrevs e he.1
      simp only [Bool.not_eq_true'] at he
      exact ⟨hpv, he.2⟩
    · exact List.Nodup.sublist (List.Sublist.map HeldAction.akey List.filter_sublist) hakNd
    · exact List.Nodup.sublist (List.Sublist.map HeldAction.hash List.filter_sublist) hahNd
    · exact Nat.le_trans (length_filter_le _ _) hal
    · exact Nat.le_trans (sumBy_filter_le _ _ _) (hasum ▸ hab)
    · intro a ha
      exact hacts a (List.mem_filter.mp ha).1

theorem markerTracePreservesInv (spent : MarkerKey → Bool) (ops : List MarkerOp) :
    MarkerPoolInv (ops.foldl markerStep (markerPoolInit spent)) := by
  suffices ∀ s, MarkerPoolInv s → MarkerPoolInv (ops.foldl markerStep s) from
    this _ (markerPoolInitInv spent)
  induction ops with
  | nil => intro s hs; exact hs
  | cons op rest ih =>
    intro s hs
    exact ih _ (markerStepInv s hs op)

/-- Block reset drops every held reveal whose marker became spent canonically,
    leaving no phantom entries and keeping exact byte totals. -/
theorem resetClearsSpentMarkersCleanly (s : MarkerPool) (newSpent : MarkerKey → Bool)
    (keepA : HeldAction → Bool) (k : MarkerKey) (hk : newSpent k = true) :
    hasMarker (resetMarkers s newSpent keepA) k = false := by
  unfold hasMarker resetMarkers
  simp only [List.any_eq_false, List.mem_filter, Bool.not_eq_true', beq_iff_eq]
  intro e ⟨_, hns⟩ hke
  subst hke
  simp [hk] at hns

/-- Account-pool same-`(sender, nonce)` replacement preserves exact entry count,
    preserves key uniqueness, and leaves no phantom entry for the replaced tx. -/
theorem accountReplacementNoLeak (s : LegacyPoolState) (old tx : AccountTx)
    (inv : LegacyInv s)
    (hfind : findByKey tx.key s.entries = some old)
    (hpos : 1 ≤ tx.slots ∧ tx.slots ≤ s.slotCap)
    (hbump : priceBumpOk s.priceBump old.feeCap old.tipCap tx.feeCap tx.tipCap = true)
    (hslots : s.usedSlots - old.slots + tx.slots ≤ s.slotCap)
    (hpf : proofCount s.entries - boolNat old.isProofTx +
      boolNat tx.isProofTx ≤ proofTxMaxHeld) :
    let s' := legacyStep s (.insertOrReplace tx)
    s'.entries.length = s.entries.length ∧
    (s'.entries.map AccountTx.key).Nodup ∧
    tx ∈ s'.entries ∧
    (old.hash ≠ tx.hash → old ∉ s'.entries) := by
  have hbad : (tx.slots == 0 || decide (tx.slots > s.slotCap)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  have hcond : (priceBumpOk s.priceBump old.feeCap old.tipCap tx.feeCap tx.tipCap &&
      decide (s.usedSlots - old.slots + tx.slots ≤ s.slotCap) &&
      decide (proofCount s.entries - boolNat old.isProofTx +
        boolNat tx.isProofTx ≤ proofTxMaxHeld)) = true := by
    simp [hbump, hslots, hpf]
  have hstep : legacyStep s (.insertOrReplace tx) =
      { s with entries := replaceKey tx s.entries, usedSlots := sumBy (·.slots) (replaceKey tx s.entries) } := by
    unfold legacyStep
    simp [hbad, hfind, hcond]
  rw [hstep]
  dsimp only
  refine ⟨replaceKey_length tx s.entries, by rw [replaceKey_map_keys]; exact inv.1, ?_, ?_⟩
  · -- tx ∈ replaceKey tx s.entries
    suffices ∀ es, findByKey tx.key es = some old → tx ∈ replaceKey tx es from this s.entries hfind
    intro es hf
    induction es with
    | nil => simp [findByKey] at hf
    | cons e es ih =>
      unfold findByKey at hf
      unfold replaceKey
      split at hf
      · rename_i hk; simp only [hk, ↓reduceIte, List.mem_cons, true_or]
      · rename_i hnk; simp only [hnk, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        exact Or.inr (ih hf)
  · intro hne hm
    -- old ∉ replaceKey tx s.entries when old.hash ≠ tx.hash
    suffices ∀ es, (es.map AccountTx.key).Nodup → findByKey tx.key es = some old →
        old ∈ replaceKey tx es → False from this s.entries inv.1 hfind hm
    intro es hnd hf hmem
    induction es with
    | nil => simp [findByKey] at hf
    | cons e es ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      unfold findByKey at hf
      unfold replaceKey at hmem
      split at hf
      · rename_i hk
        cases hf
        simp only [hk, ↓reduceIte, List.mem_cons] at hmem
        rcases hmem with hEq | hTail
        · exact hne (congrArg AccountTx.hash hEq)
        · exact hnd.1 (List.mem_map.mpr ⟨old, hTail, rfl⟩)
      · rename_i hnk
        simp only [hnk, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hmem
        rcases hmem with hEq | hTail
        · subst hEq
          have ⟨_, hok⟩ := findByKey_some_mem hf
          simp only [beq_iff_eq] at hnk
          exact hnk hok
        · exact ih hnd.2 hf hTail

end Ghost.TxPool

#print axioms Ghost.TxPool.startRevealLeavesHeldUnchanged
#print axioms Ghost.TxPool.startActionLeavesHeldUnchanged
#print axioms Ghost.TxPool.invalidRevealCannotOccupyMarker
#print axioms Ghost.TxPool.unverifiedInFlightDoesNotBlockHonest
#print axioms Ghost.TxPool.spentCanonicalMarkerRejected
#print axioms Ghost.TxPool.duplicateMarkerFirstWins
#print axioms Ghost.TxPool.coinAndPolicyShareMarkerDomain
#print axioms Ghost.TxPool.invalidActionCannotSquat
#print axioms Ghost.TxPool.markerStepInv
#print axioms Ghost.TxPool.markerTracePreservesInv
#print axioms Ghost.TxPool.resetClearsSpentMarkersCleanly
#print axioms Ghost.TxPool.accountReplacementNoLeak
