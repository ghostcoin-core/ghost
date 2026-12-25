import P2PLayout

namespace Ghost.P2P.RpcLimits

open Ghost.P2P

-- Dedicated namespace-isolated heavy-RPC limiters (internal/ethapi/ghostlimit.go, api.go).

structure LimiterCfg where
  maxUnits : Nat
  rate : Nat
  burst : Nat
  waitSec : Nat
  maxSources : Nat
deriving DecidableEq, Repr

def ghostReadCfg : LimiterCfg :=
  ⟨ghostReadUnits, ghostReadRate, ghostReadBurst, ghostReadWaitSec, ghostReadSources⟩

def ghostRestoreCfg : LimiterCfg :=
  ⟨ghostRestoreUnits, ghostRestoreRate, ghostRestoreBurst, ghostReadWaitSec, ghostReadSources⟩

def ethReadCfg : LimiterCfg :=
  ⟨ethReadUnits, ethReadRate, ethReadBurst, ghostReadWaitSec, ghostReadSources⟩

structure SourceBucket where
  tokens : Int
  lastSec : Nat
deriving DecidableEq, Repr

structure LimiterState where
  cfg : LimiterCfg
  inFlight : Nat
  sources : List (Nat × SourceBucket)
deriving DecidableEq, Repr

def emptyLimiter (cfg : LimiterCfg) : LimiterState :=
  ⟨cfg, 0, []⟩

def clampCost (cfg : LimiterCfg) (cost : Nat) : Nat :=
  max 1 (min cost cfg.maxUnits)

def reserveBucket (cfg : LimiterCfg) (b : SourceBucket) (nowSec cost : Nat) :
    Option SourceBucket :=
  let dt := nowSec - b.lastSec
  let refilled := min (cfg.burst : Int) (b.tokens + ((dt * cfg.rate : Nat) : Int))
  let left := refilled - (cost : Int)
  if left + ((cfg.rate * cfg.waitSec : Nat) : Int) < 0 then none
  else some ⟨left, max b.lastSec nowSec⟩

-- Returning to the previous timestamp must not refill the bucket twice.
example :
    let cfg : LimiterCfg := ⟨10, 1, 10, 0, 1⟩
    (reserveBucket cfg ⟨5, 10⟩ 5 1).bind (fun b => reserveBucket cfg b 10 1) =
      some ⟨3, 10⟩ := by decide

def lookupSource (src : Nat) : List (Nat × SourceBucket) → Option SourceBucket
  | [] => none
  | (k, v) :: rest => if k = src then some v else lookupSource src rest

def removeSource (src : Nat) (xs : List (Nat × SourceBucket)) : List (Nat × SourceBucket) :=
  xs.filter (fun p => decide (p.1 ≠ src))

def upsertSource (maxSources src : Nat) (b : SourceBucket) (xs : List (Nat × SourceBucket)) :
    List (Nat × SourceBucket) :=
  if (lookupSource src xs).isSome then
    (src, b) :: removeSource src xs
  else if maxSources == 0 then xs
  else if xs.length ≥ maxSources then
    (src, b) :: xs.take (xs.length - 1)
  else
    (src, b) :: xs

inductive Transport where
  | http
  | ws
  | ipc
  | inProcess
deriving DecidableEq, Repr

def isRemoteTransport : Transport → Bool
  | .http => true
  | .ws => true
  | .ipc => false
  | .inProcess => false

def acquireOne (st : LimiterState) (tr : Transport) (src nowSec cost : Nat) :
    Option LimiterState :=
  let c := clampCost st.cfg cost
  let sourcesAfter : Option (List (Nat × SourceBucket)) :=
    if isRemoteTransport tr then
      let b := (lookupSource src st.sources).getD ⟨Int.ofNat st.cfg.burst, nowSec⟩
      match reserveBucket st.cfg b nowSec c with
      | none => none
      | some b' => some (upsertSource st.cfg.maxSources src b' st.sources)
    else
      some st.sources
  match sourcesAfter with
  | none => none
  | some srcs' =>
    if st.inFlight + c > st.cfg.maxUnits then none
    else some { st with inFlight := st.inFlight + c, sources := srcs' }

def releaseOne (st : LimiterState) (cost : Nat) : LimiterState :=
  let c := clampCost st.cfg cost
  { st with inFlight := st.inFlight - c }

structure AllLimiters where
  ghost : LimiterState
  restore : LimiterState
  eth : LimiterState
deriving DecidableEq, Repr

def initAllLimiters : AllLimiters :=
  ⟨emptyLimiter ghostReadCfg, emptyLimiter ghostRestoreCfg, emptyLimiter ethReadCfg⟩

inductive Namespace where
  | ghost
  | restore
  | eth
deriving DecidableEq, Repr

inductive LimiterOp where
  | acquire (ns : Namespace) (tr : Transport) (src nowSec cost : Nat)
  | release (ns : Namespace) (cost : Nat)
deriving DecidableEq, Repr

def stepLimiter (st : LimiterState) (op : LimiterOp) : LimiterState :=
  match op with
  | .acquire _ tr src nowSec cost => (acquireOne st tr src nowSec cost).getD st
  | .release _ cost => releaseOne st cost

def stepAll (all : AllLimiters) (op : LimiterOp) : AllLimiters :=
  match op with
  | .acquire .ghost _ _ _ _ | .release .ghost _ => { all with ghost := stepLimiter all.ghost op }
  | .acquire .restore _ _ _ _ | .release .restore _ => { all with restore := stepLimiter all.restore op }
  | .acquire .eth _ _ _ _ | .release .eth _ => { all with eth := stepLimiter all.eth op }

def traceAll (all : AllLimiters) (ops : List LimiterOp) : AllLimiters :=
  ops.foldl stepAll all

def LimiterInv (st : LimiterState) : Prop :=
  0 < st.cfg.maxSources ∧
  st.inFlight ≤ st.cfg.maxUnits ∧
  st.sources.length ≤ st.cfg.maxSources

theorem allHeavyEthCostsWithinLimit :
    1 ≤ ethCostGetBlockReceipts ∧ ethCostGetBlockReceipts ≤ ethReadUnits ∧
    1 ≤ ethCostGetProof ∧ ethCostGetProof ≤ ethReadUnits ∧
    1 ≤ ethCostCall ∧ ethCostCall ≤ ethReadUnits ∧
    1 ≤ ethCostGetLogs ∧ ethCostGetLogs ≤ ethReadUnits ∧
    1 ≤ ethCostGetFilterLogs ∧ ethCostGetFilterLogs ≤ ethReadUnits ∧
    1 ≤ ethCostEstimateGas ∧ ethCostEstimateGas ≤ ethReadUnits ∧
    1 ≤ ethCostCreateAccessList ∧ ethCostCreateAccessList ≤ ethReadUnits := by
  decide

def opNamespace : LimiterOp → Namespace
  | .acquire ns _ _ _ _ => ns
  | .release ns _ => ns

theorem ethOpsPreserveGhostAndRestore (all : AllLimiters) (ops : List LimiterOp)
    (hEth : ∀ op ∈ ops, opNamespace op = .eth) :
    (traceAll all ops).ghost = all.ghost ∧
    (traceAll all ops).restore = all.restore := by
  unfold traceAll
  induction ops generalizing all with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    simp only [List.foldl_cons]
    have hOp := hEth op List.mem_cons_self
    have hStep : (stepAll all op).ghost = all.ghost ∧ (stepAll all op).restore = all.restore := by
      cases op with
      | acquire ns tr src now cost =>
        simp only [opNamespace] at hOp
        subst hOp
        exact ⟨rfl, rfl⟩
      | release ns cost =>
        simp only [opNamespace] at hOp
        subst hOp
        exact ⟨rfl, rfl⟩
    have hRest := ih (stepAll all op) (fun x hx => hEth x (List.mem_cons_of_mem op hx))
    exact ⟨hRest.1.trans hStep.1, hRest.2.trans hStep.2⟩

theorem restoreOpsPreserveGhostAndEth (all : AllLimiters) (ops : List LimiterOp)
    (hRes : ∀ op ∈ ops, opNamespace op = .restore) :
    (traceAll all ops).ghost = all.ghost ∧
    (traceAll all ops).eth = all.eth := by
  unfold traceAll
  induction ops generalizing all with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    simp only [List.foldl_cons]
    have hOp := hRes op List.mem_cons_self
    have hStep : (stepAll all op).ghost = all.ghost ∧ (stepAll all op).eth = all.eth := by
      cases op with
      | acquire ns tr src now cost =>
        simp only [opNamespace] at hOp
        subst hOp
        exact ⟨rfl, rfl⟩
      | release ns cost =>
        simp only [opNamespace] at hOp
        subst hOp
        exact ⟨rfl, rfl⟩
    have hRest := ih (stepAll all op) (fun x hx => hRes x (List.mem_cons_of_mem op hx))
    exact ⟨hRest.1.trans hStep.1, hRest.2.trans hStep.2⟩

private theorem removeSource_length_lt {src : Nat} {b : SourceBucket}
    {xs : List (Nat × SourceBucket)} (h : lookupSource src xs = some b) :
    (removeSource src xs).length < xs.length := by
  induction xs with
  | nil => simp [lookupSource] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold lookupSource at h
    unfold removeSource
    split at h
    · rename_i heq
      subst heq
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      have hLe := List.length_filter_le (fun p : Nat × SourceBucket => decide (¬p.1 = k')) rest
      omega
    · rename_i hne
      have hDec : decide (k' ≠ src) = true := decide_eq_true hne
      simp only [List.filter_cons, hDec, ↓reduceIte, List.length_cons]
      have hLt := ih h
      unfold removeSource at hLt
      omega

private theorem upsertSource_length_le {maxSources src : Nat} {b : SourceBucket}
    {xs : List (Nat × SourceBucket)} (hPos : 0 < maxSources) (hLe : xs.length ≤ maxSources) :
    (upsertSource maxSources src b xs).length ≤ maxSources := by
  unfold upsertSource
  cases hLook : lookupSource src xs with
  | some b0 =>
    simp only [Option.isSome_some, ↓reduceIte, List.length_cons]
    have hLt := removeSource_length_lt hLook
    omega
  | none =>
    have hNe : (maxSources == 0) = false := beq_false_of_ne (by omega)
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hNe]
    split
    · simp only [List.length_cons, List.length_take]; omega
    · simp only [List.length_cons]; omega

theorem acquirePreservesLimiterInv {st st' : LimiterState} {tr : Transport}
    {src nowSec cost : Nat} (h : LimiterInv st)
    (hOk : acquireOne st tr src nowSec cost = some st') :
    LimiterInv st' := by
  obtain ⟨hPos, hIn, hSrc⟩ := h
  unfold acquireOne at hOk
  dsimp only at hOk
  cases hSA : (if isRemoteTransport tr then
      let b := (lookupSource src st.sources).getD ⟨Int.ofNat st.cfg.burst, nowSec⟩
      match reserveBucket st.cfg b nowSec (clampCost st.cfg cost) with
      | none => none
      | some b' => some (upsertSource st.cfg.maxSources src b' st.sources)
    else some st.sources) with
  | none => rw [hSA] at hOk; contradiction
  | some srcs' =>
    rw [hSA] at hOk
    dsimp only at hOk
    split at hOk; · contradiction
    rename_i hCapOk
    injection hOk with hEq
    rw [← hEq]
    have hSrcsLen : srcs'.length ≤ st.cfg.maxSources := by
      split at hSA
      · dsimp only at hSA
        cases hRes : reserveBucket st.cfg
            ((lookupSource src st.sources).getD ⟨Int.ofNat st.cfg.burst, nowSec⟩)
            nowSec (clampCost st.cfg cost) with
        | none => rw [hRes] at hSA; contradiction
        | some b' =>
          rw [hRes] at hSA
          injection hSA with hS
          rw [← hS]
          exact upsertSource_length_le hPos hSrc
      · injection hSA with hS
        rw [← hS]
        exact hSrc
    exact ⟨hPos, by dsimp only; omega, hSrcsLen⟩

theorem limiterTraceBounded (ops : List LimiterOp) :
    let res := traceAll initAllLimiters ops
    LimiterInv res.ghost ∧ LimiterInv res.restore ∧ LimiterInv res.eth := by
  suffices ∀ all,
      (LimiterInv all.ghost ∧ LimiterInv all.restore ∧ LimiterInv all.eth) →
      let res := traceAll all ops
      LimiterInv res.ghost ∧ LimiterInv res.restore ∧ LimiterInv res.eth by
    apply this initAllLimiters
    refine ⟨⟨by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩⟩
  have hStepOne : ∀ (st : LimiterState) (op : LimiterOp), LimiterInv st → LimiterInv (stepLimiter st op) := by
    intro st op hInv
    cases op with
    | acquire _ tr src now cost =>
      dsimp only [stepLimiter]
      cases hA : acquireOne st tr src now cost with
      | none => exact hInv
      | some st' => exact acquirePreservesLimiterInv hInv hA
    | release _ cost =>
      dsimp only [stepLimiter, releaseOne]
      exact ⟨hInv.1, by dsimp only; have := hInv.2.1; omega, hInv.2.2⟩
  intro all hAll
  unfold traceAll
  induction ops generalizing all with
  | nil => exact hAll
  | cons op rest ih =>
    simp only [List.foldl_cons]
    apply ih
    cases op with
    | acquire ns tr src now cost =>
      cases ns with
      | ghost => exact ⟨hStepOne _ _ hAll.1, hAll.2.1, hAll.2.2⟩
      | restore => exact ⟨hAll.1, hStepOne _ _ hAll.2.1, hAll.2.2⟩
      | eth => exact ⟨hAll.1, hAll.2.1, hStepOne _ _ hAll.2.2⟩
    | release ns cost =>
      cases ns with
      | ghost => exact ⟨hStepOne _ _ hAll.1, hAll.2.1, hAll.2.2⟩
      | restore => exact ⟨hAll.1, hStepOne _ _ hAll.2.1, hAll.2.2⟩
      | eth => exact ⟨hAll.1, hAll.2.1, hStepOne _ _ hAll.2.2⟩

theorem tokenDebtLowerBound {cfg : LimiterCfg} {b b' : SourceBucket} {nowSec cost : Nat}
    (h : reserveBucket cfg b nowSec cost = some b') :
    b'.tokens + ((cfg.rate * cfg.waitSec : Nat) : Int) ≥ 0 ∧
    b'.tokens ≤ (cfg.burst : Int) := by
  unfold reserveBucket at h
  dsimp only at h
  split at h
  · contradiction
  rename_i hGe
  injection h with hEq
  rw [← hEq]
  dsimp only
  have hMin : min (cfg.burst : Int) (b.tokens + (((nowSec - b.lastSec) * cfg.rate : Nat) : Int))
      ≤ (cfg.burst : Int) := Int.min_le_left _ _
  omega

def instantSpend (cfg : LimiterCfg) (t : Nat) (b : SourceBucket) : List Nat → SourceBucket × Nat
  | [] => (b, 0)
  | cost :: rest =>
    match reserveBucket cfg b t cost with
    | none => instantSpend cfg t b rest
    | some b' =>
      let (bf, spent) := instantSpend cfg t b' rest
      (bf, cost + spent)

private theorem instantSpend_aux (cfg : LimiterCfg) (t : Nat) (b : SourceBucket) (costs : List Nat)
    (hTime : b.lastSec = t)
    (hLe : b.tokens ≤ (cfg.burst : Int))
    (hFloor : b.tokens + ((cfg.rate * cfg.waitSec : Nat) : Int) ≥ 0) :
    let res := instantSpend cfg t b costs
    res.1.lastSec = t ∧
    res.1.tokens + (res.2 : Int) = b.tokens ∧
    res.1.tokens + ((cfg.rate * cfg.waitSec : Nat) : Int) ≥ 0 := by
  induction costs generalizing b with
  | nil =>
    exact ⟨hTime, by simp [instantSpend], hFloor⟩
  | cons cost rest ih =>
    unfold instantSpend
    cases hRes : reserveBucket cfg b t cost with
    | none => exact ih b hTime hLe hFloor
    | some b' =>
      dsimp only
      have hBounds := tokenDebtLowerBound hRes
      have hExact : b' = ⟨b.tokens - (cost : Int), t⟩ := by
        unfold reserveBucket at hRes
        dsimp only at hRes
        rw [hTime, Nat.sub_self, Nat.zero_mul, Nat.max_eq_left (Nat.le_refl t)] at hRes
        have hMinEq : min (cfg.burst : Int) (b.tokens + ((0 : Nat) : Int)) = b.tokens := by
          have : b.tokens + ((0 : Nat) : Int) = b.tokens := by omega
          rw [this]
          exact Int.min_eq_right hLe
        rw [hMinEq] at hRes
        split at hRes
        · contradiction
        injection hRes with hEq
        exact hEq.symm
      have hb'Time : b'.lastSec = t := by rw [hExact]
      have hb'Tok : b'.tokens = b.tokens - (cost : Int) := by rw [hExact]
      have hRest := ih b' hb'Time hBounds.2 hBounds.1
      refine ⟨hRest.1, ?_, hRest.2.2⟩
      have hEq := hRest.2.1
      rw [hb'Tok] at hEq
      omega

theorem singleInstantSpendBound (cfg : LimiterCfg) (t : Nat) (costs : List Nat) :
    (instantSpend cfg t ⟨(cfg.burst : Int), t⟩ costs).2 ≤
      cfg.burst + cfg.rate * cfg.waitSec := by
  have h := instantSpend_aux cfg t ⟨(cfg.burst : Int), t⟩ costs rfl (Int.le_refl _) (by dsimp only; omega)
  have hSum := h.2.1
  have hFl := h.2.2
  dsimp only at hSum hFl
  omega

theorem maxInstantBudgets :
    ethReadCfg.burst + ethReadCfg.rate * ethReadCfg.waitSec = 128 ∧
    ghostReadCfg.burst + ghostReadCfg.rate * ghostReadCfg.waitSec = 128 ∧
    ghostRestoreCfg.burst + ghostRestoreCfg.rate * ghostRestoreCfg.waitSec = 64 := by
  decide

theorem ipcSkipsRateLimitKeepsConcurrency (st : LimiterState) (src nowSec cost : Nat) :
    (acquireOne st .ipc src nowSec cost).isSome =
      decide (st.inFlight + clampCost st.cfg cost ≤ st.cfg.maxUnits) := by
  unfold acquireOne isRemoteTransport
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hGt
    simp [decide_eq_false (by omega : ¬(st.inFlight + clampCost st.cfg cost ≤ st.cfg.maxUnits))]
  · rename_i hLe
    simp [decide_eq_true (by omega : st.inFlight + clampCost st.cfg cost ≤ st.cfg.maxUnits)]

-- RPC client source extraction and X-Forwarded-For proxy boundary (internal/ethapi/ghostlimit.go:rpcSource).

inductive RPCAddr where
  | loopback
  | ipv4 (ip : Nat)
  | ipv6 (prefix64 : Nat)
deriving DecidableEq, Repr

def resolveRPCSource (remote : RPCAddr) (forwarded : List (Option RPCAddr)) : RPCAddr :=
  if remote == .loopback then
    match forwarded.getLast? with
    | some (some a) => a
    | _ => .loopback
  else
    remote

private theorem getLast?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      simp only [List.cons_append, List.getLast?_cons_cons] at ih ⊢
      exact ih

theorem nonLoopbackIgnoresForwarded (remote : RPCAddr) (forwarded : List (Option RPCAddr))
    (hNotLoop : remote ≠ .loopback) :
    resolveRPCSource remote forwarded = remote := by
  unfold resolveRPCSource
  have hFalse : (remote == .loopback) = false := beq_false_of_ne hNotLoop
  simp [hFalse]

theorem loopbackUsesOnlyLastForwarded (prefixEntries : List (Option RPCAddr)) (client : RPCAddr) :
    resolveRPCSource .loopback (prefixEntries ++ [some client]) = client := by
  unfold resolveRPCSource
  rw [getLast?_append_singleton]
  rfl

theorem trailingInvalidFallsBackToLoopback (prefixEntries : List (Option RPCAddr)) :
    resolveRPCSource .loopback (prefixEntries ++ [none]) = .loopback := by
  unfold resolveRPCSource
  rw [getLast?_append_singleton]
  rfl

-- Log query block span cap (<= 2,000 inclusive blocks) and result count cap (<= 10,000) (eth/filters/).

def inclusiveSpan (beginBlk endBlk : Nat) : Nat :=
  endBlk - beginBlk + 1

def acceptLogRange (beginBlk endBlk : Nat) : Bool :=
  decide (beginBlk ≤ endBlk ∧ endBlk - beginBlk < maxLogBlockRange)

theorem logRangeSpanIff (beginBlk endBlk : Nat) :
    acceptLogRange beginBlk endBlk = true ↔
    beginBlk ≤ endBlk ∧ inclusiveSpan beginBlk endBlk ≤ maxLogBlockRange := by
  unfold acceptLogRange inclusiveSpan
  simp only [decide_eq_true_eq]
  omega

theorem exactMaxBlockSpanAccepted (b : Nat) :
    acceptLogRange b (b + maxLogBlockRange - 1) = true := by
  rw [logRangeSpanIff]
  unfold inclusiveSpan maxLogBlockRange
  omega

theorem oneOverMaxBlockSpanRejected (b : Nat) :
    acceptLogRange b (b + maxLogBlockRange) = false := by
  unfold acceptLogRange maxLogBlockRange
  simp only [decide_eq_false_iff_not]
  omega

theorem reversedRangeRejected {beginBlk endBlk : Nat} (h : endBlk < beginBlk) :
    acceptLogRange beginBlk endBlk = false := by
  unfold acceptLogRange
  simp only [decide_eq_false_iff_not]
  omega

-- Streaming + pending log collection matching Filter.Logs (eth/filters/filter.go).

def streamStep {α : Type} (acc : Option (List α)) (item : α) : Option (List α) :=
  match acc with
  | none => none
  | some logs =>
    if logs.length ≥ maxLogResults then none
    else some (logs ++ [item])

def collectStreamLogs {α : Type} (stream pending : List α) : Option (List α) :=
  match stream.foldl streamStep (some []) with
  | none => none
  | some logs =>
    if logs.length + pending.length > maxLogResults then none
    else some (logs ++ pending)

private theorem streamFold_iff {α : Type} (init stream : List α) (out : List α)
    (hInit : init.length ≤ maxLogResults) :
    stream.foldl streamStep (some init) = some out ↔
      init.length + stream.length ≤ maxLogResults ∧ out = init ++ stream := by
  induction stream generalizing init with
  | nil =>
    simp [hInit, eq_comm]
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    dsimp only [streamStep]
    split
    · rename_i hFull
      constructor
      · intro hNone
        have hStuck : ∀ (ys : List α), ys.foldl streamStep none = none := by
          intro ys; induction ys with
          | nil => rfl
          | cons _ r ihr => simp [List.foldl_cons, streamStep, ihr]
        rw [hStuck] at hNone
        contradiction
      · intro ⟨hLe, _⟩
        omega
    · rename_i hRoom
      have hInit' : (init ++ [x]).length ≤ maxLogResults := by simp; omega
      rw [ih (init ++ [x]) hInit']
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
      constructor
      · intro ⟨hLe, hEq⟩; exact ⟨by omega, hEq⟩
      · intro ⟨hLe, hEq⟩; exact ⟨by omega, hEq⟩

theorem streamLogsBounded {α : Type} (stream pending out : List α) :
    collectStreamLogs stream pending = some out ↔
      stream.length + pending.length ≤ maxLogResults ∧ out = stream ++ pending := by
  unfold collectStreamLogs
  cases hF : stream.foldl streamStep (some []) with
  | none =>
    constructor
    · intro h; contradiction
    · intro ⟨hLe, _⟩
      have hSome : stream.foldl streamStep (some []) = some stream :=
        (streamFold_iff [] stream stream (Nat.zero_le _)).mpr ⟨by simp; omega, rfl⟩
      rw [hSome] at hF
      contradiction
  | some logs =>
    have ⟨hSL, hEqLogs⟩ := (streamFold_iff [] stream logs (Nat.zero_le _)).mp hF
    simp only [List.nil_append] at hEqLogs
    subst hEqLogs
    dsimp only
    split
    · rename_i hOver
      constructor
      · intro h; contradiction
      · intro ⟨hLe, _⟩; omega
    · rename_i hOk
      constructor
      · intro hSome
        injection hSome with hOut
        exact ⟨by omega, hOut.symm⟩
      · intro ⟨_, hOut⟩
        rw [hOut]

def acceptLogCount (n : Nat) : Bool :=
  decide (n ≤ maxLogResults)

theorem singleAndPendingBounded (n : Nat) :
    acceptLogCount n = true ↔ n ≤ maxLogResults := by
  unfold acceptLogCount
  simp only [decide_eq_true_eq]

-- Active polling filters cap (<= 256 across all four constructors, eth/filters/api.go).

inductive FilterKind where
  | logRange (beginBlk endBlk : Nat)
  | block
  | sideBlock
  | pendingTx
deriving DecidableEq, Repr

inductive FilterOp where
  | install (id : Nat) (kind : FilterKind)
  | uninstall (id : Nat)
  | timeout (id : Nat)
deriving DecidableEq, Repr

def filterKindValid : FilterKind → Bool
  | .logRange b e => acceptLogRange b e
  | .block => true
  | .sideBlock => true
  | .pendingTx => true

def installFilter (active : List Nat) (id : Nat) (kind : FilterKind) : Option (List Nat) :=
  if !filterKindValid kind then none
  else if active.length ≥ maxActiveFilters then none
  else if id ∈ active then some active
  else some (id :: active)

def removeFilter (active : List Nat) (id : Nat) : List Nat :=
  active.filter (fun x => decide (x ≠ id))

def filterStep (active : List Nat) : FilterOp → List Nat
  | .install id kind => (installFilter active id kind).getD active
  | .uninstall id => removeFilter active id
  | .timeout id => removeFilter active id

theorem activeFiltersBoundedStep {active : List Nat} (h : active.length ≤ maxActiveFilters)
    (op : FilterOp) :
    (filterStep active op).length ≤ maxActiveFilters := by
  cases op with
  | install id kind =>
    dsimp only [filterStep]
    unfold installFilter
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · dsimp only [Option.getD_some, List.length_cons]; omega
  | uninstall id =>
    dsimp only [filterStep, removeFilter]
    exact Nat.le_trans (List.length_filter_le _ _) h
  | timeout id =>
    dsimp only [filterStep, removeFilter]
    exact Nat.le_trans (List.length_filter_le _ _) h

theorem activeFiltersBoundedTrace (ops : List FilterOp) :
    (ops.foldl filterStep []).length ≤ maxActiveFilters := by
  suffices ∀ active, active.length ≤ maxActiveFilters →
      (ops.foldl filterStep active).length ≤ maxActiveFilters by
    exact this [] (by decide)
  intro active h
  induction ops generalizing active with
  | nil => exact h
  | cons op rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (activeFiltersBoundedStep h op)

theorem atCapAllFourConstructorsRefuse {active : List Nat}
    (hFull : active.length ≥ maxActiveFilters) (id : Nat) (kind : FilterKind) :
    installFilter active id kind = none := by
  unfold installFilter
  simp only [hFull, ↓reduceIte]
  split <;> rfl

private theorem removeFilter_length_lt {active : List Nat} {id : Nat} (hMem : id ∈ active) :
    (removeFilter active id).length < active.length := by
  induction active with
  | nil => contradiction
  | cons x rest ih =>
    unfold removeFilter
    simp only [List.filter_cons]
    by_cases hx : x = id
    · subst hx
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      have hLe := List.length_filter_le (fun y : Nat => decide (¬y = x)) rest
      omega
    · have hDec : decide (x ≠ id) = true := decide_eq_true hx
      simp only [hDec, ↓reduceIte, List.length_cons]
      have hInRest : id ∈ rest := by
        simp only [List.mem_cons] at hMem
        rcases hMem with hEq | hR
        · exact absurd hEq.symm hx
        · exact hR
      have hRec := ih hInRest
      unfold removeFilter at hRec
      omega

theorem uninstallFreesSlot {active : List Nat} {id : Nat}
    (hMem : id ∈ active) (hCap : active.length = maxActiveFilters) :
    (removeFilter active id).length < maxActiveFilters := by
  have hLt := removeFilter_length_lt hMem
  omega

end Ghost.P2P.RpcLimits

#print axioms Ghost.P2P.RpcLimits.allHeavyEthCostsWithinLimit
#print axioms Ghost.P2P.RpcLimits.ethOpsPreserveGhostAndRestore
#print axioms Ghost.P2P.RpcLimits.restoreOpsPreserveGhostAndEth
#print axioms Ghost.P2P.RpcLimits.acquirePreservesLimiterInv
#print axioms Ghost.P2P.RpcLimits.limiterTraceBounded
#print axioms Ghost.P2P.RpcLimits.tokenDebtLowerBound
#print axioms Ghost.P2P.RpcLimits.singleInstantSpendBound
#print axioms Ghost.P2P.RpcLimits.maxInstantBudgets
#print axioms Ghost.P2P.RpcLimits.ipcSkipsRateLimitKeepsConcurrency
#print axioms Ghost.P2P.RpcLimits.nonLoopbackIgnoresForwarded
#print axioms Ghost.P2P.RpcLimits.loopbackUsesOnlyLastForwarded
#print axioms Ghost.P2P.RpcLimits.trailingInvalidFallsBackToLoopback
#print axioms Ghost.P2P.RpcLimits.logRangeSpanIff
#print axioms Ghost.P2P.RpcLimits.exactMaxBlockSpanAccepted
#print axioms Ghost.P2P.RpcLimits.oneOverMaxBlockSpanRejected
#print axioms Ghost.P2P.RpcLimits.reversedRangeRejected
#print axioms Ghost.P2P.RpcLimits.streamLogsBounded
#print axioms Ghost.P2P.RpcLimits.singleAndPendingBounded
#print axioms Ghost.P2P.RpcLimits.activeFiltersBoundedStep
#print axioms Ghost.P2P.RpcLimits.activeFiltersBoundedTrace
#print axioms Ghost.P2P.RpcLimits.atCapAllFourConstructorsRefuse
#print axioms Ghost.P2P.RpcLimits.uninstallFreesSlot
