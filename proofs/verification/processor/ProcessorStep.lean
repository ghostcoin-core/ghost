import ProcessorLayout

namespace Ghost.Processor
open Ghost.TxGate

-- The specification of the per-handler plan uses txgate's handler type.
def contract : ProcessorHandler → Plan
  | .publicRoot => ⟨.publicRoot, .chainAndScan, false⟩
  | .accountMsg => ⟨.accountMsg, .account, true⟩
  | other => ⟨other, .chain, true⟩

theorem dispatchExact (t : Nat) :
    nodePlan t = (processorRoute t).map contract := by
  unfold nodePlan processorRoute
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · split <;> rfl
          · rfl

theorem planAvailable (t : Nat) :
    (nodePlan t).isSome = true ↔ admittedTxType t = true := by
  rw [dispatchExact, Option.isSome_map, processorOnlyAdmitted]

-- These four fields are needed independent of the exact reveal subtype.
theorem planFlags (t : Nat) (p : Plan) (h : nodePlan t = some p) :
    admittedTxType t = true ∧
    (p.prepare = .account ↔ t = nodeGhostAccountTxType) ∧
    (p.prepare = .chainAndScan ↔ t = nodeGhostPublicRootTxType) ∧
    (p.handler = .binding ↔ t = nodeGhostBindingTxType) ∧
    (p.copyLogs = true ↔ t ≠ nodeGhostPublicRootTxType) := by
  have ok : admittedTxType t = true := (planAvailable t).mp (by rw [h]; rfl)
  refine ⟨ok, ?_⟩
  rcases (admittedIff t).mp ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [nodePlan, admittedTxType, nodeAdmittedTxTypes, isGhostRevealType, nodeRevealTxTypes,
      nodeGhostRevealTxType, nodeGhostDataRevealTxType, nodeGhostAccountTxType,
      nodeGhostPolicyRevealTxType, nodeGhostPolicyActionTxType, nodeGhostBundleTxType,
      nodeGhostBindingTxType, nodeGhostPublicRootTxType] at h <;>
    subst p <;> decide

-- A successful preparation is precisely where Process calls SetTxContext.
def prepared (b : Block) (t : Tx) : Option Plan :=
  (nodePlan t.kind).filter fun p =>
    if p.prepare = .account then t.messageOK else b.chain

def eligible (b : Block) (t : Tx) : Bool :=
  admittedTxType t.kind && (if t.kind = nodeGhostAccountTxType then t.messageOK else b.chain)

theorem contextGuard (b : Block) (t : Tx) :
    (prepared b t).isSome = eligible b t := by
  unfold prepared eligible
  cases hp : nodePlan t.kind with
  | none =>
    have no : admittedTxType t.kind = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have yes := (planAvailable t.kind).mpr h
      rw [hp] at yes
      cases yes
    simp [no]
  | some p =>
    obtain ⟨ok, account, _⟩ := planFlags _ _ hp
    simp [ok, account]

-- The root collector reads ahead after the context write. A repeated
-- root in the suffix stops that scan before the root handler is called.
def invoked (b : Block) (t : Tx) (xs : List Tx) : Option Plan :=
  (prepared b t).filter fun p =>
    if p.prepare = .chainAndScan then (nodeScan xs).isSome else true

theorem invocationGuard (b : Block) (t : Tx) (xs : List Tx) :
    (invoked b t xs).isSome =
      (eligible b t && (if t.kind = nodeGhostPublicRootTxType then (nodeScan xs).isSome else true)) := by
  rw [← contextGuard]
  unfold invoked
  cases h : prepared b t with
  | none => simp
  | some p =>
    have hp : nodePlan t.kind = some p := (Option.filter_eq_some_iff.mp h).1
    obtain ⟨_, _, scan, _⟩ := planFlags _ _ hp
    simp [scan]

-- On a handler error there is no subsequent loop state. This includes
-- failures after roots.next++ in the Go binding handler.
def step (b : Block) (c : Cursor) (t : Tx) (xs : List Tx) : Option Cursor :=
  (invoked b t xs).bind fun p =>
    if !t.handlerOK then none
    else if p.prepare = .chainAndScan then nodeInstall c xs t.claimed
    else if p.handler = .binding then nodeConsume c t.current
    else some c

def transition (c : Cursor) (t : Tx) (xs : List Tx) : Option Cursor :=
  if t.kind = nodeGhostPublicRootTxType then nodeInstall c xs t.claimed
  else if t.kind = nodeGhostBindingTxType then nodeConsume c t.current
  else some c

theorem stepExact (b : Block) (c : Cursor) (t : Tx) (xs : List Tx) :
    step b c t xs =
      if eligible b t && t.handlerOK then transition c t xs else none := by
  rw [← contextGuard]
  unfold step invoked
  cases h : prepared b t with
  | none => simp
  | some p =>
    have hp : nodePlan t.kind = some p := (Option.filter_eq_some_iff.mp h).1
    obtain ⟨_, _, scan, binding, _⟩ := planFlags _ _ hp
    by_cases root : t.kind = nodeGhostPublicRootTxType
    · have yes := scan.mpr root
      cases hs : nodeScan xs <;> cases t.handlerOK <;>
        simp [Option.filter, yes, hs, transition, root, nodeInstall]
    · have no := mt scan.mp root
      cases t.handlerOK <;> simp [Option.filter, no, binding, transition, root]

theorem invokedRoute (b : Block) (c d : Cursor) (t : Tx) (xs : List Tx)
    (h : step b c t xs = some d) :
    (invoked b t xs).map Plan.handler = processorRoute t.kind := by
  unfold step at h
  cases hi : invoked b t xs with
  | none => simp [hi] at h
  | some p =>
    have pre : prepared b t = some p := (Option.filter_eq_some_iff.mp hi).1
    have hp : nodePlan t.kind = some p := (Option.filter_eq_some_iff.mp pre).1
    rw [dispatchExact] at hp
    obtain ⟨handler, hh, eq⟩ := Option.map_eq_some_iff.mp hp
    subst p
    rw [hh]
    cases handler <;> rfl

theorem stepPasses (b : Block) (c d : Cursor) (t : Tx) (xs : List Tx) :
    step b c t xs = some d ↔
      eligible b t = true ∧ t.handlerOK = true ∧ transition c t xs = some d := by
  rw [stepExact]
  split <;> simp_all

def visibleLogs (t : Tx) : List Nat :=
  if t.kind = nodeGhostPublicRootTxType then [] else t.logs

theorem appendExact (a : Output) (t : Tx) (ha : admittedTxType t.kind = true) :
    nodeAppend a t = ⟨a.receipts ++ [t.receipt], a.logs ++ visibleLogs t, t.gasAfter⟩ := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((planAvailable _).mpr ha)
  obtain ⟨_, _, _, _, logs⟩ := planFlags _ _ hp
  simp [nodeAppend, hp, visibleLogs, logs, ite_not]

end Ghost.Processor

#print axioms Ghost.Processor.dispatchExact
#print axioms Ghost.Processor.planAvailable
#print axioms Ghost.Processor.planFlags
#print axioms Ghost.Processor.contextGuard
#print axioms Ghost.Processor.invocationGuard
#print axioms Ghost.Processor.invokedRoute
#print axioms Ghost.Processor.stepExact
#print axioms Ghost.Processor.stepPasses
#print axioms Ghost.Processor.appendExact
