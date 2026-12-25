import P2PLayout

namespace Ghost.P2P.Discovery

open Ghost.P2P

-- Packet framing and decode bounds (p2p/qsdisc/packet.go, limits.go).

def validPacketType (t : Nat) : Bool :=
  t == pingPacket || t == pongPacket || t == findnodePacket || t == neighborsPacket

def validIPLen (n : Nat) : Bool :=
  n == 4 || n == 16

structure PacketMeta where
  wireLen : Nat
  ptype : Nat
  neighborCount : Nat
  ipLens : List Nat
deriving DecidableEq, Repr

def decodeOk (p : PacketMeta) : Bool :=
  decide (0 < p.wireLen ∧ p.wireLen ≤ maxPacketSize) &&
  validPacketType p.ptype &&
  (if p.ptype == neighborsPacket then
    decide (p.neighborCount ≤ maxNeighbors) && p.ipLens.all validIPLen
   else true)

theorem decodeRejectsOversized (p : PacketMeta) (h : p.wireLen > maxPacketSize) :
    decodeOk p = false := by
  unfold decodeOk
  have : ¬(0 < p.wireLen ∧ p.wireLen ≤ maxPacketSize) := by omega
  simp [this]

theorem decodeRejectsEmpty (p : PacketMeta) (h : p.wireLen = 0) :
    decodeOk p = false := by
  unfold decodeOk
  simp [h]

theorem decodeRejectsTooManyNeighbors (p : PacketMeta)
    (ht : p.ptype = neighborsPacket) (h : p.neighborCount > maxNeighbors) :
    decodeOk p = false := by
  unfold decodeOk
  have hNot : ¬(p.neighborCount ≤ maxNeighbors) := by omega
  simp [ht, hNot]

theorem decodeBounded {p : PacketMeta} (h : decodeOk p = true) :
    1 ≤ p.wireLen ∧ p.wireLen ≤ maxPacketSize ∧
    (p.ptype = neighborsPacket → p.neighborCount ≤ maxNeighbors) := by
  unfold decodeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hPos, hMax⟩, _⟩, hRest⟩ := h
  refine ⟨by omega, hMax, ?_⟩
  intro hN
  simp only [hN, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hRest
  exact hRest.1

-- Amplification cap in handleFindnode (p2p/qsdisc/udp.go).

def shrinkFit (encLen : Nat → Nat) (reqSize : Nat) : Nat → Option (Nat × Nat)
  | 0 =>
    let b := encLen 0
    if b ≤ maxPacketSize ∧ b ≤ maxAmplification * reqSize then some (0, b) else none
  | k + 1 =>
    let b := encLen (k + 1)
    if b ≤ maxPacketSize ∧ b ≤ maxAmplification * reqSize then some (k + 1, b)
    else shrinkFit encLen reqSize k

def answerFindnode (encLen : Nat → Nat) (cookieValid proven : Bool)
    (reqSize availNodes : Nat) : Option (Nat × Nat) :=
  if !(cookieValid && proven) then none
  else shrinkFit encLen reqSize (min availNodes maxNeighbors)

private theorem shrinkFitProps (encLen : Nat → Nat) (reqSize n k bytes : Nat)
    (h : shrinkFit encLen reqSize n = some (k, bytes)) :
    k ≤ n ∧ bytes = encLen k ∧ bytes ≤ maxPacketSize ∧ bytes ≤ maxAmplification * reqSize := by
  induction n with
  | zero =>
    unfold shrinkFit at h
    dsimp only at h
    split at h
    · rename_i hCond
      injection h with hPair
      injection hPair with hk hb
      subst hk; subst hb
      exact ⟨Nat.le_refl 0, rfl, hCond.1, hCond.2⟩
    · contradiction
  | succ m ih =>
    unfold shrinkFit at h
    dsimp only at h
    split at h
    · rename_i hCond
      injection h with hPair
      injection hPair with hk hb
      subst hk; subst hb
      exact ⟨Nat.le_refl _, rfl, hCond.1, hCond.2⟩
    · obtain ⟨hk, hb, hPkt, hAmp⟩ := ih h
      exact ⟨Nat.le_trans hk (Nat.le_succ m), hb, hPkt, hAmp⟩

theorem findnodeRequiresCookieAndProven (encLen : Nat → Nat) (cookieValid proven : Bool)
    (reqSize availNodes : Nat) (h : cookieValid = false ∨ proven = false) :
    answerFindnode encLen cookieValid proven reqSize availNodes = none := by
  unfold answerFindnode
  rcases h with hc | hp
  · simp [hc]
  · simp [hp]

theorem findnodeAmplificationBound {encLen : Nat → Nat} {cookieValid proven : Bool}
    {reqSize availNodes k bytes : Nat}
    (h : answerFindnode encLen cookieValid proven reqSize availNodes = some (k, bytes)) :
    cookieValid = true ∧ proven = true ∧
    k ≤ maxNeighbors ∧ bytes ≤ maxPacketSize ∧ bytes ≤ maxAmplification * reqSize := by
  unfold answerFindnode at h
  split at h
  · contradiction
  rename_i hGate
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hGate
  obtain ⟨hk, _, hPkt, hAmp⟩ := shrinkFitProps encLen reqSize (min availNodes maxNeighbors) k bytes h
  exact ⟨hGate.1, hGate.2, Nat.le_trans hk (Nat.min_le_right _ _), hPkt, hAmp⟩

theorem findnodePaddingMatchesCap :
    maxAmplification * findnodeSize = maxPacketSize := by
  decide

-- Routing table bucket indexing and trace invariants (p2p/qsdisc/table.go).

def bucketIndex (d : Nat) : Nat :=
  if d ≤ bucketMinDistance then 0 else d - bucketMinDistance - 1

theorem bucketIndexInRange (d : Nat) (h : d ≤ hashBits) :
    bucketIndex d < numBuckets := by
  unfold bucketIndex bucketMinDistance hashBits numBuckets at *
  split <;> omega

structure TableEntry where
  id : Nat
  fails : Nat
deriving DecidableEq, Repr

structure Bucket where
  entries : List TableEntry
  replacements : List TableEntry
deriving DecidableEq, Repr

def emptyBucket : Bucket := ⟨[], []⟩

def removeByID (id : Nat) (xs : List TableEntry) : List TableEntry :=
  xs.filter (fun e => e.id != id)

def hasID (id : Nat) (xs : List TableEntry) : Bool :=
  xs.any (fun e => e.id == id)

def promote (b : Bucket) : Bucket :=
  if b.entries.length ≥ bucketSize then b
  else
    match b.replacements.reverse with
    | [] => b
    | newest :: restRev =>
      ⟨b.entries ++ [newest], restRev.reverse⟩

def bucketAdd (b : Bucket) (id : Nat) (ipAllowed : Bool) : Bucket :=
  if hasID id b.entries then
    if !ipAllowed then
      promote ⟨removeByID id b.entries, b.replacements⟩
    else
      ⟨⟨id, 0⟩ :: removeByID id b.entries, b.replacements⟩
  else
    let reps := removeByID id b.replacements
    if !ipAllowed then ⟨b.entries, reps⟩
    else if b.entries.length < bucketSize then
      ⟨⟨id, 0⟩ :: b.entries, reps⟩
    else
      let reps' := if reps.length ≥ maxReplacements then reps.tail else reps
      ⟨b.entries, reps' ++ [⟨id, 0⟩]⟩

def bucketRemove (b : Bucket) (id : Nat) : Bucket :=
  if hasID id b.entries then
    promote ⟨removeByID id b.entries, b.replacements⟩
  else
    ⟨b.entries, removeByID id b.replacements⟩

def bucketChecked (b : Bucket) (id : Nat) : Bucket :=
  if hasID id b.entries then
    ⟨⟨id, 0⟩ :: removeByID id b.entries, b.replacements⟩
  else b

def failStep (id : Nat) (e : TableEntry) : TableEntry :=
  if e.id == id then { e with fails := e.fails + 1 } else e

def bucketCheckFailed (b : Bucket) (id : Nat) : Bucket :=
  match b.entries.find? (fun e => e.id == id) with
  | none => b
  | some e =>
    if e.fails + 1 ≥ maxRevalidateFails then
      promote ⟨removeByID id b.entries, b.replacements⟩
    else
      ⟨b.entries.map (failStep id), b.replacements⟩

inductive TableOp where
  | add (dist id : Nat) (ipAllowed : Bool)
  | remove (dist id : Nat)
  | checked (dist id : Nat)
  | checkFailed (dist id : Nat)
deriving DecidableEq, Repr

structure Table where
  self : Nat
  buckets : Fin numBuckets → Bucket

def emptyTable (self : Nat) : Table :=
  ⟨self, fun _ => emptyBucket⟩

def bucketFin (d : Nat) : Fin numBuckets :=
  if h : bucketIndex d < numBuckets then ⟨bucketIndex d, h⟩
  else ⟨0, by decide⟩

def updateBucket (t : Table) (idx : Fin numBuckets) (b : Bucket) : Table :=
  { t with buckets := fun i => if i = idx then b else t.buckets i }

def tableStep (t : Table) : TableOp → Table
  | .add d id ipOk =>
    if id == t.self then t
    else
      let idx := bucketFin d
      updateBucket t idx (bucketAdd (t.buckets idx) id ipOk)
  | .remove d id =>
    let idx := bucketFin d
    updateBucket t idx (bucketRemove (t.buckets idx) id)
  | .checked d id =>
    let idx := bucketFin d
    updateBucket t idx (bucketChecked (t.buckets idx) id)
  | .checkFailed d id =>
    let idx := bucketFin d
    updateBucket t idx (bucketCheckFailed (t.buckets idx) id)

def tableTrace (t : Table) (ops : List TableOp) : Table :=
  ops.foldl tableStep t

def BucketInv (self : Nat) (b : Bucket) : Prop :=
  b.entries.length ≤ bucketSize ∧
  b.replacements.length ≤ maxReplacements ∧
  (∀ e ∈ b.entries, e.id ≠ self) ∧
  (∀ e ∈ b.replacements, e.id ≠ self)

def TableInv (t : Table) : Prop :=
  ∀ i : Fin numBuckets, BucketInv t.self (t.buckets i)

private theorem removeByID_length_lt {id : Nat} {xs : List TableEntry}
    (hHas : hasID id xs = true) : (removeByID id xs).length < xs.length := by
  induction xs with
  | nil => simp [hasID] at hHas
  | cons x rest ih =>
    unfold hasID at hHas
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hHas
    unfold removeByID
    simp only [List.filter_cons]
    by_cases hx : x.id = id
    · simp [hx]
      have hLe : (rest.filter (fun e => e.id != id)).length ≤ rest.length :=
        List.length_filter_le _ _
      omega
    · have hne : (x.id != id) = true := by simp [hx]
      simp only [hne, ↓reduceIte, List.length_cons]
      have hRest : hasID id rest = true := by
        rcases hHas with h1 | h2
        · exact absurd h1 hx
        · exact h2
      have hLt := ih hRest
      unfold removeByID at hLt
      omega

private theorem removeByID_length_le (id : Nat) (xs : List TableEntry) :
    (removeByID id xs).length ≤ xs.length :=
  List.length_filter_le _ _

private theorem removeByID_mem {id : Nat} {xs : List TableEntry} {e : TableEntry}
    (h : e ∈ removeByID id xs) : e ∈ xs :=
  (List.mem_filter.mp h).1

private theorem promotePreserves {self : Nat} {b : Bucket} (h : BucketInv self b) :
    BucketInv self (promote b) := by
  obtain ⟨hE, hR, hES, hRS⟩ := h
  unfold promote
  split
  · exact ⟨hE, hR, hES, hRS⟩
  rename_i hLt
  cases hRev : b.replacements.reverse with
  | nil => exact ⟨hE, hR, hES, hRS⟩
  | cons newest restRev =>
    have hLenRev : b.replacements.length = restRev.length + 1 := by
      have := congrArg List.length hRev
      simp at this
      exact this
    have hMemNew : newest ∈ b.replacements := by
      have : newest ∈ b.replacements.reverse := by rw [hRev]; exact List.mem_cons_self
      exact List.mem_reverse.mp this
    have hMemRest : ∀ e ∈ restRev.reverse, e ∈ b.replacements := by
      intro e he
      have : e ∈ restRev := List.mem_reverse.mp he
      have : e ∈ b.replacements.reverse := by rw [hRev]; exact List.mem_cons_of_mem newest this
      exact List.mem_reverse.mp this
    dsimp only [BucketInv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he1 | rfl
      · exact hES e he1
      · exact hRS e hMemNew
    · intro e he
      exact hRS e (hMemRest e he)

private theorem bucketAddPreserves {self id : Nat} {b : Bucket} {ipOk : Bool}
    (hNotSelf : id ≠ self) (h : BucketInv self b) :
    BucketInv self (bucketAdd b id ipOk) := by
  obtain ⟨hE, hR, hES, hRS⟩ := h
  unfold bucketAdd
  split
  · rename_i hIn
    have hLt := removeByID_length_lt hIn
    split
    · apply promotePreserves
      dsimp only [BucketInv]
      refine ⟨by omega, hR, ?_, hRS⟩
      intro e he; exact hES e (removeByID_mem he)
    · dsimp only [BucketInv]
      refine ⟨?_, hR, ?_, hRS⟩
      · simp; omega
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · exact hNotSelf
        · exact hES e (removeByID_mem he')
  · have hRLe : (removeByID id b.replacements).length ≤ maxReplacements :=
      Nat.le_trans (removeByID_length_le id b.replacements) hR
    have hRNotSelf : ∀ e ∈ removeByID id b.replacements, e.id ≠ self :=
      fun e he => hRS e (removeByID_mem he)
    dsimp only
    split
    · exact ⟨hE, hRLe, hES, hRNotSelf⟩
    · split
      · rename_i _ hRoom
        dsimp only [BucketInv]
        refine ⟨by simp; omega, hRLe, ?_, hRNotSelf⟩
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · exact hNotSelf
        · exact hES e he'
      · dsimp only [BucketInv]
        refine ⟨hE, ?_, hES, ?_⟩
        · split
          · rename_i hFull
            have hPos : 0 < maxReplacements := by decide
            simp only [List.length_append, List.length_singleton, List.length_tail]
            omega
          · rename_i hRoomR
            simp only [List.length_append, List.length_singleton]
            omega
        · intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he1 | rfl
          · split at he1
            · cases hL : removeByID id b.replacements with
              | nil => simp [hL] at he1
              | cons hd tl =>
                rw [hL] at he1
                simp only [List.tail_cons] at he1
                exact hRNotSelf e (by rw [hL]; exact List.mem_cons_of_mem hd he1)
            · exact hRNotSelf e he1
          · exact hNotSelf

private theorem bucketRemovePreserves {self id : Nat} {b : Bucket} (h : BucketInv self b) :
    BucketInv self (bucketRemove b id) := by
  obtain ⟨hE, hR, hES, hRS⟩ := h
  unfold bucketRemove
  split
  · apply promotePreserves
    exact ⟨Nat.le_trans (removeByID_length_le id b.entries) hE, hR,
      fun e he => hES e (removeByID_mem he), hRS⟩
  · exact ⟨hE, Nat.le_trans (removeByID_length_le id b.replacements) hR,
      hES, fun e he => hRS e (removeByID_mem he)⟩

private theorem bucketCheckedPreserves {self id : Nat} {b : Bucket} (h : BucketInv self b) :
    BucketInv self (bucketChecked b id) := by
  obtain ⟨hE, hR, hES, hRS⟩ := h
  unfold bucketChecked
  split
  · rename_i hIn
    have hLt := removeByID_length_lt hIn
    have hIdNotSelf : id ≠ self := by
      unfold hasID at hIn
      obtain ⟨e, heMem, heEq⟩ := List.any_eq_true.mp hIn
      simp only [beq_iff_eq] at heEq
      rw [← heEq]
      exact hES e heMem
    dsimp only [BucketInv]
    refine ⟨by simp; omega, hR, ?_, hRS⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he'
    · exact hIdNotSelf
    · exact hES e (removeByID_mem he')
  · exact ⟨hE, hR, hES, hRS⟩

private theorem bucketCheckFailedPreserves {self id : Nat} {b : Bucket} (h : BucketInv self b) :
    BucketInv self (bucketCheckFailed b id) := by
  obtain ⟨hE, hR, hES, hRS⟩ := h
  unfold bucketCheckFailed
  cases hFind : b.entries.find? (fun e => e.id == id) with
  | none => exact ⟨hE, hR, hES, hRS⟩
  | some eFound =>
    dsimp only
    split
    · apply promotePreserves
      exact ⟨Nat.le_trans (removeByID_length_le id b.entries) hE, hR,
        fun e he => hES e (removeByID_mem he), hRS⟩
    · dsimp only [BucketInv]
      refine ⟨by simp [hE], hR, ?_, hRS⟩
      intro e he
      obtain ⟨e0, he0Mem, hMap⟩ := List.mem_map.mp he
      rw [← hMap]
      unfold failStep
      split
      · exact hES e0 he0Mem
      · exact hES e0 he0Mem

theorem emptyTableInv (self : Nat) : TableInv (emptyTable self) := by
  intro _
  dsimp only [emptyTable, emptyBucket, BucketInv]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro e he; contradiction
  · intro e he; contradiction

theorem tableStepPreservesInv {t : Table} (h : TableInv t) (op : TableOp) :
    TableInv (tableStep t op) := by
  cases op with
  | add d id ipOk =>
    dsimp only [tableStep]
    split
    · exact h
    · rename_i hNe
      simp only [beq_iff_eq] at hNe
      intro i
      dsimp only [updateBucket]
      split
      · exact bucketAddPreserves hNe (h _)
      · exact h i
  | remove d id =>
    intro i
    dsimp only [tableStep, updateBucket]
    split
    · exact bucketRemovePreserves (h _)
    · exact h i
  | checked d id =>
    intro i
    dsimp only [tableStep, updateBucket]
    split
    · exact bucketCheckedPreserves (h _)
    · exact h i
  | checkFailed d id =>
    intro i
    dsimp only [tableStep, updateBucket]
    split
    · exact bucketCheckFailedPreserves (h _)
    · exact h i

theorem tableTracePreservesInv {t : Table} (h : TableInv t) (ops : List TableOp) :
    TableInv (tableTrace t ops) := by
  induction ops generalizing t with
  | nil => exact h
  | cons op rest ih => exact ih (tableStepPreservesInv h op)

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

def totalEntries (t : Table) : Nat :=
  sumFin (fun i => (t.buckets i).entries.length)

def totalReplacements (t : Table) : Nat :=
  sumFin (fun i => (t.buckets i).replacements.length)

private theorem foldl_add_bound {α : Type} (xs : List α) (f : α → Nat) (c init : Nat)
    (hf : ∀ x ∈ xs, f x ≤ c) :
    xs.foldl (fun acc x => acc + f x) init ≤ init + xs.length * c := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hx : f x ≤ c := hf x List.mem_cons_self
    have hRest := ih (init + f x) (fun y hy => hf y (List.mem_cons_of_mem x hy))
    have hMul : (rest.length + 1) * c = c + rest.length * c := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem totalEntriesBounded {t : Table} (h : TableInv t) :
    totalEntries t ≤ numBuckets * bucketSize := by
  unfold totalEntries sumFin
  have hb := foldl_add_bound (List.finRange numBuckets)
    (fun i => (t.buckets i).entries.length) bucketSize 0 (fun i _ => (h i).1)
  simp only [List.length_finRange, Nat.zero_add] at hb
  exact hb

theorem totalReplacementsBounded {t : Table} (h : TableInv t) :
    totalReplacements t ≤ numBuckets * maxReplacements := by
  unfold totalReplacements sumFin
  have hb := foldl_add_bound (List.finRange numBuckets)
    (fun i => (t.buckets i).replacements.length) maxReplacements 0 (fun i _ => (h i).2.1)
  simp only [List.length_finRange, Nat.zero_add] at hb
  exact hb

theorem selfNeverInTable {t : Table} (h : TableInv t) (i : Fin numBuckets) (e : TableEntry)
    (hMem : e ∈ (t.buckets i).entries ∨ e ∈ (t.buckets i).replacements) :
    e.id ≠ t.self := by
  rcases hMem with he | hr
  · exact (h i).2.2.1 e he
  · exact (h i).2.2.2 e hr

-- Verification sliding-window start budget (p2p/qsdisc/udp.go).

structure VerifyStart where
  key : Nat
  source : Nat
  atTime : Nat
  remote : Bool
deriving DecidableEq, Repr

def pruneStarts (now : Nat) (xs : List VerifyStart) : List VerifyStart :=
  xs.filter (fun s => decide (now - s.atTime < verifyIntervalSec))

def VerifyInv (xs : List VerifyStart) : Prop :=
  xs.length ≤ maxVerifyStarts ∧
  (xs.filter (·.remote)).length ≤ maxRemoteVerifyStarts ∧
  ∀ src, (xs.filter (fun s => s.source == src)).length ≤ maxSourceVerifyStarts

def chargeStart (now key source : Nat) (remote : Bool) (xs : List VerifyStart) :
    Option (List VerifyStart) :=
  let active := pruneStarts now xs
  if active.any (fun s => s.key == key) then none
  else if active.length ≥ maxVerifyStarts then none
  else if remote && (active.filter (·.remote)).length ≥ maxRemoteVerifyStarts then none
  else if (active.filter (fun s => s.source == source)).length ≥ maxSourceVerifyStarts then none
  else some (active ++ [⟨key, source, now, remote⟩])

private theorem filter_sublist_length {α : Type} (p q : α → Bool) (xs : List α) :
    ((xs.filter p).filter q).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases hp : p x <;> cases hq : q x
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [List.filter_cons, hp, hq, ↓reduceIte, Bool.false_eq_true]; exact ih
    · simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]; omega

private theorem prunePreservesVerifyInv {now : Nat} {xs : List VerifyStart} (h : VerifyInv xs) :
    VerifyInv (pruneStarts now xs) := by
  obtain ⟨hTot, hRmt, hSrc⟩ := h
  unfold pruneStarts
  refine ⟨Nat.le_trans (List.length_filter_le _ _) hTot, ?_, ?_⟩
  · exact Nat.le_trans (filter_sublist_length _ _ xs) hRmt
  · intro src
    exact Nat.le_trans (filter_sublist_length _ _ xs) (hSrc src)

theorem chargeStartPreservesInv {now key source : Nat} {remote : Bool}
    {xs xs' : List VerifyStart}
    (h : VerifyInv xs) (hOk : chargeStart now key source remote xs = some xs') :
    VerifyInv xs' := by
  have hAct := prunePreservesVerifyInv (now := now) h
  obtain ⟨_, hRmtAct, hSrcAct⟩ := hAct
  unfold chargeStart at hOk
  dsimp only at hOk
  split at hOk; · contradiction
  split at hOk; · contradiction
  rename_i _ hTotLt
  split at hOk; · contradiction
  rename_i hRmtCheck
  split at hOk; · contradiction
  rename_i hSrcLt
  injection hOk with hEq
  rw [← hEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    cases remote
    · simp; exact hRmtAct
    · simp only [↓reduceIte, List.length_singleton]
      simp only [Bool.true_and, decide_eq_true_eq] at hRmtCheck
      omega
  · intro s
    simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases hs : source = s
    · subst hs
      simp only [beq_self_eq_true, ↓reduceIte, List.length_singleton]
      omega
    · have hFalse : (source == s) = false := beq_false_of_ne hs
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      exact hSrcAct s

def verifyTraceStep (xs : List VerifyStart) (op : Nat × Nat × Nat × Bool) : List VerifyStart :=
  match chargeStart op.1 op.2.1 op.2.2.1 op.2.2.2 xs with
  | some xs' => xs'
  | none => xs

theorem verifyTraceBounded (ops : List (Nat × Nat × Nat × Bool)) :
    VerifyInv (ops.foldl verifyTraceStep []) := by
  suffices ∀ xs, VerifyInv xs → VerifyInv (ops.foldl verifyTraceStep xs) by
    apply this []
    exact ⟨by decide, by decide, fun _ => Nat.zero_le _⟩
  intro xs hxs
  induction ops generalizing xs with
  | nil => exact hxs
  | cons op rest ih =>
    apply ih
    unfold verifyTraceStep
    cases hStep : chargeStart op.1 op.2.1 op.2.2.1 op.2.2.2 xs with
    | none => exact hxs
    | some xs' => exact chargeStartPreservesInv hxs hStep

theorem verifyCooldownEnforced {now key src src' t0 : Nat} {r r' : Bool} {xs : List VerifyStart}
    (hMem : ⟨key, src, t0, r⟩ ∈ xs) (hFresh : now - t0 < verifyIntervalSec) :
    chargeStart now key src' r' xs = none := by
  unfold chargeStart
  have hInPrune : ⟨key, src, t0, r⟩ ∈ pruneStarts now xs := by
    unfold pruneStarts
    exact List.mem_filter.mpr ⟨hMem, decide_eq_true hFresh⟩
  have hAny : (pruneStarts now xs).any (fun s => s.key == key) = true :=
    List.any_eq_true.mpr ⟨⟨key, src, t0, r⟩, hInPrune, by simp⟩
  simp [hAny]

theorem localLookupHeadroom :
    maxVerifyStarts - maxRemoteVerifyStarts = 256 ∧
    maxPendingPings - maxRemotePings - maxChallengePings = 32 := by
  decide

-- Pending ping slot partition (p2p/qsdisc/udp.go).

structure PingState where
  total : Nat
  remote : Nat
  challenge : Nat
deriving DecidableEq, Repr

def PingInv (s : PingState) : Prop :=
  s.total ≤ maxPendingPings ∧
  s.remote ≤ maxRemotePings ∧
  s.challenge ≤ maxChallengePings ∧
  s.remote + s.challenge ≤ s.total

inductive PingKind where
  | localPing
  | remotePing
  | challengePing
deriving DecidableEq, Repr

def startPing (s : PingState) (k : PingKind) : Option PingState :=
  if s.total ≥ maxPendingPings then none
  else match k with
  | .localPing => some ⟨s.total + 1, s.remote, s.challenge⟩
  | .remotePing =>
    if s.remote ≥ maxRemotePings then none
    else some ⟨s.total + 1, s.remote + 1, s.challenge⟩
  | .challengePing =>
    if s.challenge ≥ maxChallengePings then none
    else some ⟨s.total + 1, s.remote, s.challenge + 1⟩

theorem startPingPreservesInv {s s' : PingState} {k : PingKind}
    (h : PingInv s) (hOk : startPing s k = some s') : PingInv s' := by
  obtain ⟨hT, hR, hC, hSum⟩ := h
  unfold startPing at hOk
  split at hOk; · contradiction
  cases k with
  | localPing =>
    dsimp only at hOk
    injection hOk with hEq; rw [← hEq]
    dsimp only [PingInv]
    exact ⟨by omega, hR, hC, by omega⟩
  | remotePing =>
    dsimp only at hOk
    split at hOk; · contradiction
    injection hOk with hEq; rw [← hEq]
    dsimp only [PingInv]
    exact ⟨by omega, by omega, hC, by omega⟩
  | challengePing =>
    dsimp only at hOk
    split at hOk; · contradiction
    injection hOk with hEq; rw [← hEq]
    dsimp only [PingInv]
    exact ⟨by omega, hR, by omega, by omega⟩

-- Cookie reserve protection on per-source token bucket (p2p/qsdisc/udp.go).

def bucketTake (tokens : Nat) (hasCookie : Bool) : Option Nat :=
  let reserve := if hasCookie then 0 else cookieReserve
  if tokens < reserve + 1 then none else some (tokens - 1)

theorem forgedNeverDrainsCookieReserve {tokens tokens' : Nat}
    (h : bucketTake tokens false = some tokens') :
    tokens' ≥ cookieReserve ∧ (bucketTake tokens' true).isSome = true := by
  unfold bucketTake at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · contradiction
  injection h with hEq
  have hGe : tokens' ≥ cookieReserve := by omega
  have hPos : cookieReserve ≥ 1 := by decide
  refine ⟨hGe, ?_⟩
  unfold bucketTake
  simp only [↓reduceIte]
  have hNotLt : ¬(tokens' < 0 + 1) := by omega
  simp [hNotLt]

end Ghost.P2P.Discovery

#print axioms Ghost.P2P.Discovery.decodeRejectsOversized
#print axioms Ghost.P2P.Discovery.decodeRejectsEmpty
#print axioms Ghost.P2P.Discovery.decodeRejectsTooManyNeighbors
#print axioms Ghost.P2P.Discovery.decodeBounded
#print axioms Ghost.P2P.Discovery.findnodeRequiresCookieAndProven
#print axioms Ghost.P2P.Discovery.findnodeAmplificationBound
#print axioms Ghost.P2P.Discovery.findnodePaddingMatchesCap
#print axioms Ghost.P2P.Discovery.bucketIndexInRange
#print axioms Ghost.P2P.Discovery.emptyTableInv
#print axioms Ghost.P2P.Discovery.tableStepPreservesInv
#print axioms Ghost.P2P.Discovery.tableTracePreservesInv
#print axioms Ghost.P2P.Discovery.totalEntriesBounded
#print axioms Ghost.P2P.Discovery.totalReplacementsBounded
#print axioms Ghost.P2P.Discovery.selfNeverInTable
#print axioms Ghost.P2P.Discovery.chargeStartPreservesInv
#print axioms Ghost.P2P.Discovery.verifyTraceBounded
#print axioms Ghost.P2P.Discovery.verifyCooldownEnforced
#print axioms Ghost.P2P.Discovery.localLookupHeadroom
#print axioms Ghost.P2P.Discovery.startPingPreservesInv
#print axioms Ghost.P2P.Discovery.forgedNeverDrainsCookieReserve
