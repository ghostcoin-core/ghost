import P2PLayout

namespace Ghost.P2P.PeerBan

open Ghost.P2P

-- Bounded LRU cache matching common/lru/basiclru.go (head = MRU, tail = LRU).

structure LRU (α β : Type) where
  cap : Nat
  entries : List (α × β)
deriving DecidableEq, Repr

def lruLookup [DecidableEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest => if k' = k then some v else lruLookup k rest

def lruRemove [DecidableEq α] (k : α) (xs : List (α × β)) : List (α × β) :=
  xs.filter (fun p => decide (p.1 ≠ k))

def lruDropLast (xs : List (α × β)) : List (α × β) :=
  xs.take (xs.length - 1)

def lruGet [DecidableEq α] (c : LRU α β) (k : α) : Option β × LRU α β :=
  match lruLookup k c.entries with
  | none => (none, c)
  | some v => (some v, ⟨c.cap, (k, v) :: lruRemove k c.entries⟩)

def lruAdd [DecidableEq α] (c : LRU α β) (k : α) (v : β) : LRU α β :=
  if (lruLookup k c.entries).isSome then
    ⟨c.cap, (k, v) :: lruRemove k c.entries⟩
  else if c.cap == 0 then c
  else if c.entries.length ≥ c.cap then
    ⟨c.cap, (k, v) :: lruDropLast c.entries⟩
  else
    ⟨c.cap, (k, v) :: c.entries⟩

def LRUInv [DecidableEq α] (c : LRU α β) : Prop :=
  0 < c.cap ∧ c.entries.length ≤ c.cap ∧ (c.entries.map Prod.fst).Nodup

private theorem lruLookup_some_mem [DecidableEq α] {k : α} {v : β} {xs : List (α × β)}
    (h : lruLookup k xs = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [lruLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold lruLookup at h
    split at h
    · rename_i heq
      injection h with hv
      subst heq; subst hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem lruLookup_none_not_mem_fst [DecidableEq α] {k : α} {xs : List (α × β)}
    (h : lruLookup k xs = none) : k ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold lruLookup at h
    split at h
    · contradiction
    · rename_i hne
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun heq => hne heq.symm, ih h⟩

private theorem lruRemove_length_lt [DecidableEq α] {k : α} {v : β} {xs : List (α × β)}
    (h : lruLookup k xs = some v) : (lruRemove k xs).length < xs.length := by
  induction xs with
  | nil => simp [lruLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold lruLookup at h
    unfold lruRemove
    split at h
    · rename_i heq
      subst heq
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      have hLe := List.length_filter_le (fun p : α × β => decide (¬p.1 = k')) rest
      omega
    · rename_i hne
      have hDec : decide (k' ≠ k) = true := decide_eq_true hne
      simp only [List.filter_cons, hDec, ↓reduceIte, List.length_cons]
      have hLt := ih h
      unfold lruRemove at hLt
      omega

private theorem lruRemove_not_mem_fst [DecidableEq α] (k : α) (xs : List (α × β)) :
    k ∉ (lruRemove k xs).map Prod.fst := by
  intro hMem
  obtain ⟨p, hpMem, hpFst⟩ := List.mem_map.mp hMem
  unfold lruRemove at hpMem
  have hNe := of_decide_eq_true (List.mem_filter.mp hpMem).2
  exact hNe hpFst

private theorem nodup_filter_map_fst [DecidableEq α] (f : α × β → Bool) (xs : List (α × β))
    (h : (xs.map Prod.fst).Nodup) : ((xs.filter f).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨hNotMem, hRest⟩ := h
    simp only [List.filter_cons]
    cases hf : f p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hRest
    · simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hRest⟩
      intro hIn
      obtain ⟨q, hqF, hqEq⟩ := List.mem_map.mp hIn
      have hqMem := (List.mem_filter.mp hqF).1
      exact hNotMem (List.mem_map.mpr ⟨q, hqMem, hqEq⟩)

private theorem nodup_take_map_fst [DecidableEq α] (n : Nat) (xs : List (α × β))
    (h : (xs.map Prod.fst).Nodup) : ((xs.take n).map Prod.fst).Nodup := by
  induction xs generalizing n with
  | nil => simp
  | cons p rest ih =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [List.map_cons, List.nodup_cons] at h
      simp only [List.take_succ_cons, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih m h.2⟩
      intro hIn
      obtain ⟨q, hqT, hqEq⟩ := List.mem_map.mp hIn
      exact h.1 (List.mem_map.mpr ⟨q, List.mem_of_mem_take hqT, hqEq⟩)

theorem lruEmptyInv [DecidableEq α] {cap : Nat} (hCap : 0 < cap) :
    LRUInv (⟨cap, []⟩ : LRU α β) :=
  ⟨hCap, Nat.zero_le _, List.nodup_nil⟩

theorem lruGetPreservesInv [DecidableEq α] {c : LRU α β} {k : α} (h : LRUInv c) :
    LRUInv (lruGet c k).2 := by
  obtain ⟨hPos, hLen, hNodup⟩ := h
  unfold lruGet
  cases hLook : lruLookup k c.entries with
  | none => exact ⟨hPos, hLen, hNodup⟩
  | some v =>
    dsimp only [LRUInv]
    have hLt := lruRemove_length_lt hLook
    refine ⟨hPos, by simp; omega, ?_⟩
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨lruRemove_not_mem_fst k c.entries, nodup_filter_map_fst _ c.entries hNodup⟩

theorem lruAddPreservesInv [DecidableEq α] {c : LRU α β} {k : α} {v : β} (h : LRUInv c) :
    LRUInv (lruAdd c k v) := by
  obtain ⟨hPos, hLen, hNodup⟩ := h
  unfold lruAdd
  cases hLook : lruLookup k c.entries with
  | some v0 =>
    simp only [Option.isSome_some, ↓reduceIte]
    dsimp only [LRUInv]
    have hLt := lruRemove_length_lt hLook
    refine ⟨hPos, by simp; omega, ?_⟩
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨lruRemove_not_mem_fst k c.entries, nodup_filter_map_fst _ c.entries hNodup⟩
  | none =>
    have hCapNe : (c.cap == 0) = false := beq_false_of_ne (by omega)
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hCapNe]
    have hNotMem := lruLookup_none_not_mem_fst hLook
    split
    · rename_i hFull
      dsimp only [LRUInv, lruDropLast]
      refine ⟨hPos, ?_, ?_⟩
      · simp only [List.length_cons, List.length_take]; omega
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, nodup_take_map_fst _ c.entries hNodup⟩
        intro hIn
        obtain ⟨q, hqT, hqEq⟩ := List.mem_map.mp hIn
        exact hNotMem (List.mem_map.mpr ⟨q, List.mem_of_mem_take hqT, hqEq⟩)
    · rename_i hRoom
      dsimp only [LRUInv]
      refine ⟨hPos, by simp; omega, ?_⟩
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨hNotMem, hNodup⟩

theorem lruEvictsOldest [DecidableEq α] {c : LRU α β} {k oldK : α} {v oldV : β}
    {front : List (α × β)}
    (hInv : LRUInv c)
    (hFull : c.entries.length = c.cap)
    (hEntries : c.entries = front ++ [(oldK, oldV)])
    (hFresh : lruLookup k c.entries = none) :
    (lruAdd c k v).entries.length = c.cap ∧
    lruLookup k (lruAdd c k v).entries = some v ∧
    lruLookup oldK (lruAdd c k v).entries = none := by
  obtain ⟨hPos, _, hNodup⟩ := hInv
  have hCapNe : (c.cap == 0) = false := beq_false_of_ne (by omega)
  have hDrop : lruDropLast c.entries = front := by
    unfold lruDropLast
    rw [hEntries]
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
    exact List.take_left
  have hRes : lruAdd c k v = ⟨c.cap, (k, v) :: front⟩ := by
    unfold lruAdd
    rw [hFresh, hCapNe]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hFull, ge_iff_le,
      Nat.le_refl, hDrop]
  rw [hRes]
  have hFrontLen : front.length + 1 = c.cap := by
    rw [← hFull, hEntries]; simp
  have hOldNotInFront : oldK ∉ front.map Prod.fst := by
    rw [hEntries, List.map_append, List.map_cons, List.map_nil] at hNodup
    have hDisj := (List.nodup_append.mp hNodup).2.2
    intro hMem
    exact hDisj oldK hMem oldK List.mem_cons_self rfl
  have hKNeOld : k ≠ oldK := by
    intro hEq
    subst hEq
    have hNot := lruLookup_none_not_mem_fst hFresh
    rw [hEntries] at hNot
    exact hNot (List.mem_map.mpr ⟨(k, oldV), List.mem_append_right front List.mem_cons_self, rfl⟩)
  refine ⟨by simp; omega, by simp [lruLookup], ?_⟩
  unfold lruLookup
  have hNe : k ≠ oldK := hKNeOld
  simp only [hNe, ↓reduceIte]
  cases hOld : lruLookup oldK front with
  | none => rfl
  | some w =>
    exfalso
    exact hOldNotInFront (List.mem_map.mpr ⟨(oldK, w), lruLookup_some_mem hOld, rfl⟩)

-- Ban keys and loopback exemption (eth/handler_eth.go:peerSubnet, eth/peerban.go).

inductive BanKey where
  | peer (id : Nat)
  | subnetV4 (ip : Nat)
  | subnetV6 (prefix64 : Nat)
deriving DecidableEq, Repr

inductive PeerAddr where
  | invalid
  | loopback
  | ipv4 (ip : Nat)
  | ipv6 (prefix64 : Nat)
deriving DecidableEq, Repr

def peerSubnet : PeerAddr → Option BanKey
  | .invalid => none
  | .loopback => none
  | .ipv4 ip => some (.subnetV4 ip)
  | .ipv6 p64 => some (.subnetV6 p64)

def keysFor (peerID : Nat) (addr : PeerAddr) : List BanKey :=
  match peerSubnet addr with
  | none => [.peer peerID]
  | some sub => [.peer peerID, sub]

theorem loopbackNeverHasSubnet : peerSubnet .loopback = none := rfl

-- Ban entry state machine, strikes, window reset, and exponential backoff.

structure BanEntry where
  strikes : Nat
  lastStrike : Option Nat
  bans : Nat
  bannedUntil : Option Nat
deriving DecidableEq, Repr

def emptyBanEntry : BanEntry := ⟨0, none, 0, none⟩

def isEntryBanned (now : Nat) (e : BanEntry) : Bool :=
  match e.bannedUntil with
  | none => false
  | some deadline => decide (now < deadline)

def backoffDuration (bans : Nat) : Nat :=
  min peerBanMaxDurationSec (peerBanDurationSec * (2 ^ bans))

def applyBan (now : Nat) (e : BanEntry) : BanEntry :=
  let deadline := now + backoffDuration e.bans
  let nextUntil := match e.bannedUntil with
    | none => some deadline
    | some prev => some (max prev deadline)
  ⟨0, e.lastStrike, e.bans + 1, nextUntil⟩

def recordInvalidSigEntry (now : Nat) (e : BanEntry) : BanEntry × Bool :=
  let baseStrikes :=
    match e.lastStrike with
    | some last =>
      if now - last > peerBanWindowSec && !isEntryBanned now e then 0 else e.strikes
    | none => e.strikes
  let nextStrikes := baseStrikes + 1
  let e1 : BanEntry := { e with strikes := nextStrikes, lastStrike := some now }
  if nextStrikes ≥ peerBanSigStrikes then
    (applyBan now e1, true)
  else
    (e1, false)

def recordProofDropEntry (now : Nat) (e : BanEntry) : BanEntry :=
  applyBan now { e with lastStrike := some now }

theorem backoffBounded (bans : Nat) :
    peerBanDurationSec ≤ backoffDuration bans ∧
    backoffDuration bans ≤ peerBanMaxDurationSec := by
  unfold backoffDuration
  have hPow : 1 ≤ 2 ^ bans := Nat.one_le_two_pow
  have hMul : peerBanDurationSec ≤ peerBanDurationSec * (2 ^ bans) := by
    calc peerBanDurationSec = peerBanDurationSec * 1 := (Nat.mul_one _).symm
      _ ≤ peerBanDurationSec * (2 ^ bans) := Nat.mul_le_mul_left _ hPow
  have hBaseLeMax : peerBanDurationSec ≤ peerBanMaxDurationSec := by decide
  exact ⟨Nat.le_min.mpr ⟨hBaseLeMax, hMul⟩, Nat.min_le_left _ _⟩

theorem backoffSchedule :
    backoffDuration 0 = 900 ∧
    backoffDuration 1 = 1800 ∧
    backoffDuration 2 = 3600 ∧
    backoffDuration 3 = 3600 := by
  decide

theorem firstSigStrikeDoesNotBan (now : Nat) :
    (recordInvalidSigEntry now emptyBanEntry).2 = false ∧
    isEntryBanned now (recordInvalidSigEntry now emptyBanEntry).1 = false ∧
    (recordInvalidSigEntry now emptyBanEntry).1.strikes = 1 := by
  unfold recordInvalidSigEntry emptyBanEntry peerBanSigStrikes isEntryBanned
  simp

theorem secondSigStrikeInWindowBans (now1 now2 : Nat)
    (hWin : now2 - now1 ≤ peerBanWindowSec) :
    let e1 := (recordInvalidSigEntry now1 emptyBanEntry).1
    let res := recordInvalidSigEntry now2 e1
    res.2 = true ∧
    ∀ t, t < now2 + peerBanDurationSec → isEntryBanned t res.1 = true := by
  have hNotGt : ¬(now2 - now1 > peerBanWindowSec) := by omega
  unfold recordInvalidSigEntry emptyBanEntry
  dsimp only
  simp only [show ¬(1 ≥ peerBanSigStrikes) by decide, ↓reduceIte,
    decide_eq_false hNotGt, Bool.false_and, Bool.false_eq_true,
    show 1 + 1 ≥ peerBanSigStrikes by decide, true_and]
  intro t ht
  unfold applyBan isEntryBanned backoffDuration
  dsimp only
  have hD : min peerBanMaxDurationSec (peerBanDurationSec * 2 ^ 0) = peerBanDurationSec := by decide
  rw [hD]
  exact decide_eq_true ht

theorem staleSigStrikeResets (now1 now2 : Nat)
    (hStale : now2 - now1 > peerBanWindowSec) :
    let e1 := (recordInvalidSigEntry now1 emptyBanEntry).1
    let res := recordInvalidSigEntry now2 e1
    res.2 = false ∧ res.1.strikes = 1 ∧ isEntryBanned now2 res.1 = false := by
  unfold recordInvalidSigEntry emptyBanEntry
  dsimp only
  simp only [show ¬(1 ≥ peerBanSigStrikes) by decide, ↓reduceIte,
    isEntryBanned, Bool.not_false, Bool.and_true, decide_eq_true hStale, and_self]

theorem proofDropBansImmediately (now : Nat) (e : BanEntry) :
    ∀ t, t < now + peerBanDurationSec → isEntryBanned t (recordProofDropEntry now e) = true := by
  intro t ht
  have hGe := (backoffBounded e.bans).1
  unfold recordProofDropEntry applyBan isEntryBanned
  dsimp only
  cases e.bannedUntil with
  | none =>
    dsimp only
    exact decide_eq_true (by omega)
  | some prev =>
    dsimp only
    exact decide_eq_true (by omega)

theorem banExpiresAtDeadline (now : Nat) (e : BanEntry) (hNone : e.bannedUntil = none) :
    let e' := applyBan now e
    (∀ t, t < now + backoffDuration e.bans → isEntryBanned t e' = true) ∧
    (∀ t, t ≥ now + backoffDuration e.bans → isEntryBanned t e' = false) := by
  unfold applyBan isEntryBanned
  rw [hNone]
  dsimp only
  exact ⟨fun t ht => decide_eq_true ht, fun t ht => decide_eq_false (by omega)⟩

-- Tracker operations over bounded LRU.

abbrev BanTracker := LRU BanKey BanEntry

def emptyBanTracker (cap : Nat) : BanTracker := ⟨cap, []⟩

def trackerIsBanned (now : Nat) (tr : BanTracker) (keys : List BanKey) : Bool :=
  keys.any fun k =>
    match lruLookup k tr.entries with
    | none => false
    | some e => isEntryBanned now e

def trackerRecordInvalidSigOne (now : Nat) (tr : BanTracker) (k : BanKey) : BanTracker × Bool :=
  let (found, tr1) := lruGet tr k
  let e := found.getD emptyBanEntry
  let (e', banned) := recordInvalidSigEntry now e
  (lruAdd tr1 k e', banned)

def trackerRecordInvalidSig (now : Nat) (tr : BanTracker) (keys : List BanKey) : BanTracker × Bool :=
  keys.foldl (fun (acc, b) k =>
    let (acc', b') := trackerRecordInvalidSigOne now acc k
    (acc', b || b')) (tr, false)

def trackerRecordProofDropOne (now : Nat) (tr : BanTracker) (k : BanKey) : BanTracker :=
  let (found, tr1) := lruGet tr k
  let e := found.getD emptyBanEntry
  lruAdd tr1 k (recordProofDropEntry now e)

def trackerRecordProofDrop (now : Nat) (tr : BanTracker) (keys : List BanKey) : BanTracker :=
  keys.foldl (trackerRecordProofDropOne now) tr

theorem trackerInvalidSigPreservesInv {now : Nat} {tr : BanTracker} {keys : List BanKey}
    (h : LRUInv tr) : LRUInv (trackerRecordInvalidSig now tr keys).1 := by
  unfold trackerRecordInvalidSig
  suffices ∀ b, LRUInv (keys.foldl (fun (acc, flag) k =>
      let (acc', flag') := trackerRecordInvalidSigOne now acc k
      (acc', flag || flag')) (tr, b)).1 by
    exact this false
  intro b
  induction keys generalizing tr b with
  | nil => exact h
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold trackerRecordInvalidSigOne
    exact lruAddPreservesInv (lruGetPreservesInv h)

theorem trackerProofDropPreservesInv {now : Nat} {tr : BanTracker} {keys : List BanKey}
    (h : LRUInv tr) : LRUInv (trackerRecordProofDrop now tr keys) := by
  unfold trackerRecordProofDrop
  induction keys generalizing tr with
  | nil => exact h
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold trackerRecordProofDropOne
    exact lruAddPreservesInv (lruGetPreservesInv h)

private theorem lruLookup_lruRemove_other [DecidableEq α] {k1 k2 : α} (hNe : k1 ≠ k2)
    (xs : List (α × β)) : lruLookup k2 (lruRemove k1 xs) = lruLookup k2 xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold lruRemove
    simp only [List.filter_cons]
    by_cases hk : k' = k1
    · subst hk
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hBack : lruLookup k2 (rest.filter (fun p => decide (¬p.1 = k'))) = lruLookup k2 (lruRemove k' rest) := rfl
      have hCons : lruLookup k2 ((k', v') :: rest) = lruLookup k2 rest := by
        simp [lruLookup, hNe]
      rw [hBack, ih, hCons]
    · have hDec : decide (k' ≠ k1) = true := decide_eq_true hk
      simp only [hDec, ↓reduceIte]
      have hBack : lruLookup k2 ((k', v') :: rest.filter (fun p => decide (p.1 ≠ k1))) =
          if k' = k2 then some v' else lruLookup k2 (lruRemove k1 rest) := rfl
      rw [hBack, ih]
      rfl

private theorem lruLookup_lruGet_other [DecidableEq α] {c : LRU α β} {k1 k2 : α}
    (hNe : k1 ≠ k2) : lruLookup k2 (lruGet c k1).2.entries = lruLookup k2 c.entries := by
  unfold lruGet
  cases hL : lruLookup k1 c.entries with
  | none => rfl
  | some v =>
    dsimp only [lruLookup]
    simp only [hNe, ↓reduceIte]
    exact lruLookup_lruRemove_other hNe c.entries

private theorem lruLookup_lruAdd_none_other [DecidableEq α] {c : LRU α β} {k1 k2 : α} {v : β}
    (hNe : k1 ≠ k2) (hNone : lruLookup k2 c.entries = none) :
    lruLookup k2 (lruAdd c k1 v).entries = none := by
  unfold lruAdd
  cases hL : lruLookup k1 c.entries with
  | some _ =>
    simp only [Option.isSome_some, ↓reduceIte]
    unfold lruLookup
    simp only [hNe, ↓reduceIte]
    cases hR : lruLookup k2 (lruRemove k1 c.entries) with
    | none => rfl
    | some w =>
      exfalso
      have hMem := (List.mem_filter.mp (lruLookup_some_mem hR)).1
      exact lruLookup_none_not_mem_fst hNone (List.mem_map.mpr ⟨(k2, w), hMem, rfl⟩)
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split
    · exact hNone
    · split
      · unfold lruLookup
        simp only [hNe, ↓reduceIte]
        cases hT : lruLookup k2 (lruDropLast c.entries) with
        | none => rfl
        | some w =>
          exfalso
          have hMem := List.mem_of_mem_take (lruLookup_some_mem hT)
          exact lruLookup_none_not_mem_fst hNone (List.mem_map.mpr ⟨(k2, w), hMem, rfl⟩)
      · unfold lruLookup
        simp only [hNe, ↓reduceIte]
        exact hNone

theorem loopbackNeverBansOtherPeer {now t id1 id2 : Nat} {tr : BanTracker}
    (hNe : id1 ≠ id2)
    (hClean : lruLookup (.peer id2) tr.entries = none) :
    let trSig := (trackerRecordInvalidSig now tr (keysFor id1 .loopback)).1
    let trPrf := trackerRecordProofDrop now tr (keysFor id1 .loopback)
    trackerIsBanned t trSig (keysFor id2 .loopback) = false ∧
    trackerIsBanned t trPrf (keysFor id2 .loopback) = false := by
  have hKeyNe : BanKey.peer id1 ≠ BanKey.peer id2 := fun h => hNe (BanKey.peer.inj h)
  have hSigNone : lruLookup (.peer id2)
      (trackerRecordInvalidSig now tr (keysFor id1 .loopback)).1.entries = none := by
    unfold keysFor peerSubnet trackerRecordInvalidSig trackerRecordInvalidSigOne
    dsimp only [List.foldl_cons, List.foldl_nil]
    apply lruLookup_lruAdd_none_other hKeyNe
    rw [lruLookup_lruGet_other hKeyNe]
    exact hClean
  have hPrfNone : lruLookup (.peer id2)
      (trackerRecordProofDrop now tr (keysFor id1 .loopback)).entries = none := by
    unfold keysFor peerSubnet trackerRecordProofDrop trackerRecordProofDropOne
    dsimp only [List.foldl_cons, List.foldl_nil]
    apply lruLookup_lruAdd_none_other hKeyNe
    rw [lruLookup_lruGet_other hKeyNe]
    exact hClean
  constructor
  · unfold trackerIsBanned
    have hKeys : keysFor id2 .loopback = [.peer id2] := rfl
    rw [hKeys]
    simp [hSigNone]
  · unfold trackerIsBanned
    have hKeys : keysFor id2 .loopback = [.peer id2] := rfl
    rw [hKeys]
    simp [hPrfNone]

private theorem lruLookup_lruAdd_self [DecidableEq α] {c : LRU α β} {k : α} {v : β}
    (hPos : 0 < c.cap) : lruLookup k (lruAdd c k v).entries = some v := by
  unfold lruAdd
  cases hL : lruLookup k c.entries with
  | some _ =>
    simp [lruLookup]
  | none =>
    have hCapNe : (c.cap == 0) = false := beq_false_of_ne (by omega)
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hCapNe]
    split <;> simp [lruLookup]

private theorem lruLookup_lruAdd_prev [DecidableEq α] {c : LRU α β} {k1 k2 : α} {v1 v2 : β}
    (hRoom : c.entries.length < c.cap) (hNe : k1 ≠ k2)
    (hLook2 : lruLookup k2 c.entries = some v2) :
    lruLookup k2 (lruAdd c k1 v1).entries = some v2 := by
  unfold lruAdd
  cases hL : lruLookup k1 c.entries with
  | some _ =>
    simp only [Option.isSome_some, ↓reduceIte]
    unfold lruLookup
    simp only [hNe, ↓reduceIte, lruLookup_lruRemove_other hNe c.entries, hLook2]
  | none =>
    have hCapNe : (c.cap == 0) = false := beq_false_of_ne (by omega)
    have hNotFull : ¬(c.entries.length ≥ c.cap) := by omega
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hCapNe, hNotFull]
    unfold lruLookup
    simp only [hNe, ↓reduceIte, hLook2]

theorem nonLoopbackSubnetBansSiblingPeer {now t id1 id2 ip cap : Nat}
    (hCap : 2 ≤ cap) (ht : t < now + peerBanDurationSec) :
    let tr := trackerRecordProofDrop now (emptyBanTracker cap) (keysFor id1 (.ipv4 ip))
    trackerIsBanned t tr (keysFor id2 (.ipv4 ip)) = true := by
  have hPos : 0 < cap := by omega
  have hSubIn : lruLookup (.subnetV4 ip)
      (trackerRecordProofDrop now (emptyBanTracker cap) (keysFor id1 (.ipv4 ip))).entries =
      some (recordProofDropEntry now emptyBanEntry) := by
    have hKeys : keysFor id1 (.ipv4 ip) = [.peer id1, .subnetV4 ip] := rfl
    rw [hKeys]
    unfold trackerRecordProofDrop
    simp only [List.foldl_cons, List.foldl_nil]
    have hFirst : trackerRecordProofDropOne now (emptyBanTracker cap) (.peer id1) =
        lruAdd (emptyBanTracker cap) (.peer id1) (recordProofDropEntry now emptyBanEntry) := rfl
    rw [hFirst]
    unfold trackerRecordProofDropOne
    have hNe : BanKey.peer id1 ≠ BanKey.subnetV4 ip := by intro h; cases h
    have hNotIn : lruLookup (.subnetV4 ip)
        (lruAdd (emptyBanTracker cap) (.peer id1) (recordProofDropEntry now emptyBanEntry)).entries = none :=
      lruLookup_lruAdd_none_other hNe rfl
    have hGet : lruGet (lruAdd (emptyBanTracker cap) (.peer id1) (recordProofDropEntry now emptyBanEntry))
        (.subnetV4 ip) = (none, lruAdd (emptyBanTracker cap) (.peer id1) (recordProofDropEntry now emptyBanEntry)) := by
      unfold lruGet; rw [hNotIn]
    rw [hGet]
    dsimp only [Option.getD_none]
    exact lruLookup_lruAdd_self (c := lruAdd (emptyBanTracker cap) (.peer id1) (recordProofDropEntry now emptyBanEntry))
      (by
        unfold lruAdd emptyBanTracker
        have hCapNe : (cap == 0) = false := beq_false_of_ne (by omega)
        have hNotGe : ¬(0 ≥ cap) := by omega
        simp [lruLookup, hCapNe, hNotGe, hPos])
  unfold trackerIsBanned
  have hKeys2 : keysFor id2 (.ipv4 ip) = [.peer id2, .subnetV4 ip] := rfl
  rw [hKeys2]
  simp only [List.any_cons, List.any_nil, Bool.or_false, hSubIn]
  rw [proofDropBansImmediately now emptyBanEntry t ht]
  simp

-- Mixed batch independence and ErrProofUnsupported immunity (eth/handler.go, core/txpool/proofcheck.go).

inductive TxOutcome where
  | ok
  | sigFailed
  | proofFailed
  | proofRejectedBefore
  | proofOversized
  | proofUnsupported
  | proofBusy
  | stateError
deriving DecidableEq, Repr

def proofCharged : TxOutcome → Bool
  | .proofFailed => true
  | .proofRejectedBefore => true
  | .proofOversized => true
  | _ => false

def isSigFailed : TxOutcome → Bool
  | .sigFailed => true
  | _ => false

structure BatchResult where
  failed : Bool
  drop : Bool
  proofFails : Nat
deriving DecidableEq, Repr

def foldBatchStep (acc : BatchResult) (o : TxOutcome) : BatchResult :=
  let failed' := acc.failed || isSigFailed o
  if proofCharged o then
    let pf' := acc.proofFails + 1
    ⟨failed', acc.drop || decide (pf' ≥ proofFailLimit), pf'⟩
  else
    ⟨failed', acc.drop, acc.proofFails⟩

def foldBatch (startFails : Nat) (outcomes : List TxOutcome) : BatchResult :=
  outcomes.foldl foldBatchStep ⟨false, false, startFails⟩

def applyHandlerBatch (now peerID : Nat) (addr : PeerAddr) (startFails : Nat)
    (tr : BanTracker) (outcomes : List TxOutcome) : BanTracker × Nat × Bool :=
  let res := foldBatch startFails outcomes
  if res.failed || res.drop then
    let keys := keysFor peerID addr
    let tr' :=
      if res.drop then trackerRecordProofDrop now tr keys
      else (trackerRecordInvalidSig now tr keys).1
    (tr', res.proofFails, true)
  else
    (tr, res.proofFails, false)

theorem unsupportedNeverCharged :
    proofCharged .proofUnsupported = false ∧ isSigFailed .proofUnsupported = false :=
  ⟨rfl, rfl⟩

theorem benignBatchNoPenalty (now peerID : Nat) (addr : PeerAddr) (startFails : Nat)
    (tr : BanTracker) (outcomes : List TxOutcome)
    (hBenign : ∀ o ∈ outcomes, proofCharged o = false ∧ isSigFailed o = false) :
    foldBatch startFails outcomes = ⟨false, false, startFails⟩ ∧
    applyHandlerBatch now peerID addr startFails tr outcomes = (tr, startFails, false) := by
  have hFold : foldBatch startFails outcomes = ⟨false, false, startFails⟩ := by
    unfold foldBatch
    induction outcomes with
    | nil => rfl
    | cons o rest ih =>
      simp only [List.foldl_cons]
      have ho := hBenign o List.mem_cons_self
      have hStep : foldBatchStep ⟨false, false, startFails⟩ o = ⟨false, false, startFails⟩ := by
        unfold foldBatchStep
        simp [ho.1, ho.2]
      rw [hStep]
      exact ih (fun x hx => hBenign x (List.mem_cons_of_mem o hx))
  refine ⟨hFold, ?_⟩
  unfold applyHandlerBatch
  rw [hFold]
  rfl

private theorem foldBatchStep_proofFails (acc : BatchResult) (o : TxOutcome) :
    (foldBatchStep acc o).proofFails = acc.proofFails + (if proofCharged o then 1 else 0) := by
  unfold foldBatchStep
  cases proofCharged o <;> simp

private theorem foldBatch_proofFails_aux (acc : BatchResult) (outcomes : List TxOutcome) :
    (outcomes.foldl foldBatchStep acc).proofFails =
      acc.proofFails + (outcomes.filter proofCharged).length := by
  induction outcomes generalizing acc with
  | nil => simp
  | cons o rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih, foldBatchStep_proofFails]
    cases proofCharged o <;> simp <;> omega

private theorem foldBatch_failed_aux (acc : BatchResult) (outcomes : List TxOutcome) :
    (outcomes.foldl foldBatchStep acc).failed =
      (acc.failed || outcomes.any isSigFailed) := by
  induction outcomes generalizing acc with
  | nil => simp
  | cons o rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    have hStep : (foldBatchStep acc o).failed = (acc.failed || isSigFailed o) := by
      unfold foldBatchStep
      cases proofCharged o <;> rfl
    rw [hStep, Bool.or_assoc]

private theorem foldBatch_drop_aux (acc : BatchResult) (outcomes : List TxOutcome)
    (hMon : acc.drop = false → acc.proofFails < proofFailLimit) :
    (outcomes.foldl foldBatchStep acc).drop =
      (acc.drop || decide (acc.proofFails + (outcomes.filter proofCharged).length ≥ proofFailLimit)) := by
  induction outcomes generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.filter_nil, List.length_nil, Nat.add_zero]
    cases hd : acc.drop
    · have hLt := hMon hd
      simp [decide_eq_false (by omega : ¬(acc.proofFails ≥ proofFailLimit))]
    · simp
  | cons o rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    have hNextMon : (foldBatchStep acc o).drop = false → (foldBatchStep acc o).proofFails < proofFailLimit := by
      intro hD
      unfold foldBatchStep at hD ⊢
      cases hC : proofCharged o
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hD ⊢
        exact hMon hD
      · simp only [hC, ↓reduceIte, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hD ⊢
        omega
    rw [ih (foldBatchStep acc o) hNextMon, foldBatchStep_proofFails]
    cases hC : proofCharged o
    · have hD : (foldBatchStep acc o).drop = acc.drop := by unfold foldBatchStep; simp [hC]
      simp [hD]
    · have hD : (foldBatchStep acc o).drop =
          (acc.drop || decide (acc.proofFails + 1 ≥ proofFailLimit)) := by
        unfold foldBatchStep; simp [hC]
      simp only [hD, ↓reduceIte, List.length_cons, Bool.or_assoc]
      congr 1
      have hSum : acc.proofFails + 1 + (rest.filter proofCharged).length =
          acc.proofFails + ((rest.filter proofCharged).length + 1) := by omega
      rw [hSum]
      by_cases h1 : acc.proofFails + 1 ≥ proofFailLimit
      · have h2 : acc.proofFails + ((rest.filter proofCharged).length + 1) ≥ proofFailLimit := by omega
        simp [h1, h2]
      · simp [h1]

theorem proofFailExactThreshold (startFails : Nat) (outcomes : List TxOutcome)
    (hBelow : startFails < proofFailLimit) :
    let res := foldBatch startFails outcomes
    res.proofFails = startFails + (outcomes.filter proofCharged).length ∧
    res.failed = outcomes.any isSigFailed ∧
    res.drop = decide (startFails + (outcomes.filter proofCharged).length ≥ proofFailLimit) := by
  unfold foldBatch
  have h1 := foldBatch_proofFails_aux ⟨false, false, startFails⟩ outcomes
  have h2 := foldBatch_failed_aux ⟨false, false, startFails⟩ outcomes
  have h3 := foldBatch_drop_aux ⟨false, false, startFails⟩ outcomes (fun _ => hBelow)
  simp only [Bool.false_or] at h2 h3
  exact ⟨h1, h2, h3⟩

theorem mixedBatchProofDropNotMaskedByInvalidSig
    {now t peerID startFails cap : Nat} {addr : PeerAddr} {outcomes : List TxOutcome}
    (hCap : 2 ≤ cap)
    (hBelow : startFails < proofFailLimit)
    (hHasSig : outcomes.any isSigFailed = true)
    (hHitsProof : startFails + (outcomes.filter proofCharged).length ≥ proofFailLimit)
    (ht : t < now + peerBanDurationSec) :
    let out := applyHandlerBatch now peerID addr startFails (emptyBanTracker cap) outcomes
    out.2.2 = true ∧ trackerIsBanned t out.1 [.peer peerID] = true := by
  have hRes := proofFailExactThreshold startFails outcomes hBelow
  have hDrop : (foldBatch startFails outcomes).drop = true := by
    rw [hRes.2.2]; exact decide_eq_true hHitsProof
  have hFailed : (foldBatch startFails outcomes).failed = true := by
    rw [hRes.2.1]; exact hHasSig
  have hPos : 0 < cap := by omega
  have hCapNe : (cap == 0) = false := beq_false_of_ne (by omega)
  have hCapGt0 : ¬(0 ≥ cap) := by omega
  unfold applyHandlerBatch
  dsimp only
  rw [hFailed, hDrop]
  simp only [Bool.or_self, ↓reduceIte, true_and]
  have hPeer1 : trackerRecordProofDropOne now (emptyBanTracker cap) (.peer peerID) =
      ⟨cap, [(.peer peerID, recordProofDropEntry now emptyBanEntry)]⟩ := by
    unfold trackerRecordProofDropOne emptyBanTracker lruGet lruAdd
    simp [lruLookup, hCapNe, hCapGt0]
  have hPeerIn : lruLookup (.peer peerID)
      (trackerRecordProofDrop now (emptyBanTracker cap) (keysFor peerID addr)).entries =
      some (recordProofDropEntry now emptyBanEntry) := by
    cases hSub : peerSubnet addr with
    | none =>
      have hKeys : keysFor peerID addr = [.peer peerID] := by unfold keysFor; rw [hSub]
      rw [hKeys]
      unfold trackerRecordProofDrop
      simp only [List.foldl_cons, List.foldl_nil, hPeer1]
      simp [lruLookup]
    | some sub =>
      have hSubNe : sub ≠ BanKey.peer peerID := by
        cases addr <;> simp [peerSubnet] at hSub
        · rw [← hSub]; intro h; cases h
        · rw [← hSub]; intro h; cases h
      have hKeys : keysFor peerID addr = [.peer peerID, sub] := by unfold keysFor; rw [hSub]
      rw [hKeys]
      unfold trackerRecordProofDrop
      simp only [List.foldl_cons, List.foldl_nil, hPeer1]
      unfold trackerRecordProofDropOne
      have hNeSymm : BanKey.peer peerID ≠ sub := Ne.symm hSubNe
      have hGet : lruGet ⟨cap, [(.peer peerID, recordProofDropEntry now emptyBanEntry)]⟩ sub =
          (none, ⟨cap, [(.peer peerID, recordProofDropEntry now emptyBanEntry)]⟩) := by
        unfold lruGet
        simp [lruLookup, hNeSymm]
      rw [hGet]
      dsimp only [Option.getD_none]
      exact lruLookup_lruAdd_prev (by simp; omega) hSubNe (by simp [lruLookup])
  unfold trackerIsBanned
  simp only [List.any_cons, List.any_nil, Bool.or_false, hPeerIn]
  exact proofDropBansImmediately now emptyBanEntry t ht

-- Banned peer refusal across eth and snap handlers without leaking pending snap state (eth/handler.go, eth/peerset.go).

structure PeerSetState where
  peers : List Nat
  snapWait : List Nat
  snapPend : List Nat
deriving DecidableEq, Repr

def removeNat (id : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun x => decide (x ≠ id))

def registerSnap (id : Nat) (hasEthCap : Bool) (ps : PeerSetState) : Option PeerSetState :=
  if !hasEthCap then none
  else if id ∈ ps.peers ∨ id ∈ ps.snapPend then none
  else if id ∈ ps.snapWait then
    some { ps with snapWait := removeNat id ps.snapWait }
  else
    some { ps with snapPend := id :: ps.snapPend }

def waitSnap (id : Nat) (hasSnapCap : Bool) (ps : PeerSetState) : Option (PeerSetState × Bool) :=
  if !hasSnapCap then some (ps, false)
  else if id ∈ ps.peers ∨ id ∈ ps.snapWait then none
  else if id ∈ ps.snapPend then
    some ({ ps with snapPend := removeNat id ps.snapPend }, true)
  else
    some ({ ps with snapWait := id :: ps.snapWait }, false)

def completeEthAdmission (id : Nat) (trusted banned : Bool) (ps : PeerSetState) :
    PeerSetState × Bool :=
  if !trusted && banned then (ps, false)
  else ({ ps with peers := id :: ps.peers }, true)

theorem snapWithoutEthRefused (id : Nat) (ps : PeerSetState) :
    registerSnap id false ps = none := by
  rfl

private theorem not_mem_removeNat (id : Nat) (xs : List Nat) : id ∉ removeNat id xs := by
  intro h
  unfold removeNat at h
  exact (of_decide_eq_true (List.mem_filter.mp h).2) rfl

theorem bannedPeerRefusedSnapFirst {id : Nat} {ps : PeerSetState}
    (hNoPeer : id ∉ ps.peers) (hNoPend : id ∉ ps.snapPend) (hNoWait : id ∉ ps.snapWait) :
    ∃ ps1 ps2,
      registerSnap id true ps = some ps1 ∧
      waitSnap id true ps1 = some (ps2, true) ∧
      let (ps3, accepted) := completeEthAdmission id false true ps2
      accepted = false ∧ id ∉ ps3.peers ∧ id ∉ ps3.snapPend ∧ id ∉ ps3.snapWait := by
  have hReg : registerSnap id true ps = some { ps with snapPend := id :: ps.snapPend } := by
    unfold registerSnap
    simp [hNoPeer, hNoPend, hNoWait]
  refine ⟨{ ps with snapPend := id :: ps.snapPend },
    { ps with snapPend := removeNat id (id :: ps.snapPend) }, hReg, ?_, ?_⟩
  · unfold waitSnap
    simp [hNoPeer, hNoWait]
  · unfold completeEthAdmission
    dsimp only
    exact ⟨rfl, hNoPeer, not_mem_removeNat id (id :: ps.snapPend), hNoWait⟩

theorem bannedPeerRefusedEthFirst {id : Nat} {ps : PeerSetState}
    (hNoPeer : id ∉ ps.peers) (hNoPend : id ∉ ps.snapPend) (hNoWait : id ∉ ps.snapWait) :
    ∃ ps1 ps2,
      waitSnap id true ps = some (ps1, false) ∧
      registerSnap id true ps1 = some ps2 ∧
      let (ps3, accepted) := completeEthAdmission id false true ps2
      accepted = false ∧ id ∉ ps3.peers ∧ id ∉ ps3.snapPend ∧ id ∉ ps3.snapWait := by
  have hWait : waitSnap id true ps = some ({ ps with snapWait := id :: ps.snapWait }, false) := by
    unfold waitSnap
    simp [hNoPeer, hNoPend, hNoWait]
  refine ⟨{ ps with snapWait := id :: ps.snapWait },
    { ps with snapWait := removeNat id (id :: ps.snapWait) }, hWait, ?_, ?_⟩
  · unfold registerSnap
    simp [hNoPeer, hNoPend]
  · unfold completeEthAdmission
    dsimp only
    exact ⟨rfl, hNoPeer, hNoPend, not_mem_removeNat id (id :: ps.snapWait)⟩

end Ghost.P2P.PeerBan

#print axioms Ghost.P2P.PeerBan.lruEmptyInv
#print axioms Ghost.P2P.PeerBan.lruGetPreservesInv
#print axioms Ghost.P2P.PeerBan.lruAddPreservesInv
#print axioms Ghost.P2P.PeerBan.lruEvictsOldest
#print axioms Ghost.P2P.PeerBan.loopbackNeverHasSubnet
#print axioms Ghost.P2P.PeerBan.backoffBounded
#print axioms Ghost.P2P.PeerBan.backoffSchedule
#print axioms Ghost.P2P.PeerBan.firstSigStrikeDoesNotBan
#print axioms Ghost.P2P.PeerBan.secondSigStrikeInWindowBans
#print axioms Ghost.P2P.PeerBan.staleSigStrikeResets
#print axioms Ghost.P2P.PeerBan.proofDropBansImmediately
#print axioms Ghost.P2P.PeerBan.banExpiresAtDeadline
#print axioms Ghost.P2P.PeerBan.trackerInvalidSigPreservesInv
#print axioms Ghost.P2P.PeerBan.trackerProofDropPreservesInv
#print axioms Ghost.P2P.PeerBan.loopbackNeverBansOtherPeer
#print axioms Ghost.P2P.PeerBan.nonLoopbackSubnetBansSiblingPeer
#print axioms Ghost.P2P.PeerBan.unsupportedNeverCharged
#print axioms Ghost.P2P.PeerBan.benignBatchNoPenalty
#print axioms Ghost.P2P.PeerBan.proofFailExactThreshold
#print axioms Ghost.P2P.PeerBan.mixedBatchProofDropNotMaskedByInvalidSig
#print axioms Ghost.P2P.PeerBan.snapWithoutEthRefused
#print axioms Ghost.P2P.PeerBan.bannedPeerRefusedSnapFirst
#print axioms Ghost.P2P.PeerBan.bannedPeerRefusedEthFirst
