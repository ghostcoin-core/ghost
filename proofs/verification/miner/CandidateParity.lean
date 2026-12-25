import MinerLayout

namespace Ghost.Miner

/-- Modeled receipt produced for an accepted transaction. -/
structure Receipt (Payload : Type) where
  txIndex : Nat
  gasUsed : Nat
  cumulativeGas : Nat
  payload : Payload
  deriving DecidableEq, Repr

/-- Single-transaction execution outcome. A failing attempt may leave
    arbitrary tentative state and gas-pool mutations before returning. -/
inductive StepOutcome (State Payload : Type) where
  | ok (postState : State) (gasCost : Nat) (payload : Payload)
  | fail (dirtyState : State) (dirtyGasPool : Nat)
  deriving DecidableEq, Repr

/-- Miner candidate block-building environment (`miner/worker.go`). -/
structure CandidateEnv (State Tx Payload : Type) where
  state : State
  gasPool : Nat
  usedGas : Nat
  tcount : Nat
  txs : List Tx
  receipts : List (Receipt Payload)
  deriving DecidableEq, Repr

/-- Block importer execution state (`core/state_processor.go`). -/
structure ImportState (State Payload : Type) where
  state : State
  gasPool : Nat
  usedGas : Nat
  receipts : List (Receipt Payload)
  deriving DecidableEq, Repr

/-- Fresh candidate environment at the start of block assembly. -/
def initEnv {State Tx Payload : Type} (s0 : State) (gasLimit : Nat) :
    CandidateEnv State Tx Payload :=
  ⟨s0, gasLimit, 0, 0, [], []⟩

/-- One candidate transaction attempt in `miner/worker.go`: save `(snap, gp)`,
    run execution, revert both state and gas pool on failure, and append the
    transaction and receipt only on success. -/
def minerStep {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (tx : Tx) :
    CandidateEnv State Tx Payload :=
  let snap := env.state
  let savedGas := env.gasPool
  match exec env.state env.gasPool tx with
  | .fail _ _ =>
    { env with state := snap, gasPool := savedGas }
  | .ok postState gasCost payload =>
    if gasCost ≤ env.gasPool then
      let nextUsed := env.usedGas + gasCost
      let rcpt : Receipt Payload := ⟨env.tcount, gasCost, nextUsed, payload⟩
      { state := postState
        gasPool := env.gasPool - gasCost
        usedGas := nextUsed
        tcount := env.tcount + 1
        txs := env.txs ++ [tx]
        receipts := env.receipts ++ [rcpt] }
    else
      { env with state := snap, gasPool := savedGas }

/-- Run a sequence of candidate transactions through the miner loop. -/
def minerRun {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (candidates : List Tx) :
    CandidateEnv State Tx Payload :=
  candidates.foldl (minerStep exec) env

/-- One transaction step during block import (`core/state_processor.go`).
    Any failure aborts the entire block. -/
def importStep {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (imp : ImportState State Payload) (tx : Tx) :
    Option (ImportState State Payload) :=
  match exec imp.state imp.gasPool tx with
  | .fail _ _ => none
  | .ok postState gasCost payload =>
    if gasCost ≤ imp.gasPool then
      let nextUsed := imp.usedGas + gasCost
      let rcpt : Receipt Payload := ⟨imp.receipts.length, gasCost, nextUsed, payload⟩
      some
        { state := postState
          gasPool := imp.gasPool - gasCost
          usedGas := nextUsed
          receipts := imp.receipts ++ [rcpt] }
    else
      none

/-- Fold block import execution over a sealed block's transaction list. -/
def importFold {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload) :
    ImportState State Payload → List Tx → Option (ImportState State Payload)
  | imp, [] => some imp
  | imp, tx :: rest =>
    match importStep exec imp tx with
    | none => none
    | some imp' => importFold exec imp' rest

/-- Execute a sealed block's transaction list from parent state and gas limit. -/
def importRun {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (s0 : State) (gasLimit : Nat) (txs : List Tx) :
    Option (ImportState State Payload) :=
  importFold exec ⟨s0, gasLimit, 0, []⟩ txs

/-- Packing refinement: every candidate accepted by the miner's local check
    (such as `ApplyGhostBundleForPacking`) is accepted with the exact same
    post-state, gas cost and receipt payload by consensus block import. -/
def Refines {State Tx Payload : Type}
    (minerExec importExec : State → Nat → Tx → StepOutcome State Payload) : Prop :=
  ∀ s gp tx post cost payload,
    minerExec s gp tx = .ok post cost payload →
    importExec s gp tx = .ok post cost payload

theorem refinesSelf {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload) :
    Refines exec exec := by
  intro _ _ _ _ _ _ h
  exact h

theorem layoutCandidateGuards :
    rollbackGuardedPaths = 4 ∧
    allPathsSaveAndRestoreStateAndGas = true ∧
    commitDispatchesAllPaths = true ∧
    validateStateChecksPolicyCoinbase = true ∧
    validateStateCheckCount = 6 ∧
    insertChainValidatesState = true := by
  decide

/-- Any failing candidate transaction restores both state and gas pool
    identically and leaves usedGas, tcount, txs and receipts untouched. -/
theorem failedCandidateRestoresAll {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (tx : Tx)
    (dirtyState : State) (dirtyGasPool : Nat)
    (hfail : exec env.state env.gasPool tx = .fail dirtyState dirtyGasPool) :
    minerStep exec env tx = env := by
  simp [minerStep, hfail]

/-- A candidate whose gas cost exceeds the remaining gas pool is also rolled
    back completely. -/
theorem gasOverflowRestoresAll {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (tx : Tx)
    (postState : State) (gasCost : Nat) (payload : Payload)
    (hok : exec env.state env.gasPool tx = .ok postState gasCost payload)
    (hover : ¬ gasCost ≤ env.gasPool) :
    minerStep exec env tx = env := by
  simp [minerStep, hok, hover]

theorem gasConservationStep {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (tx : Tx) (gasLimit : Nat)
    (hinv : env.gasPool + env.usedGas = gasLimit) :
    (minerStep exec env tx).gasPool + (minerStep exec env tx).usedGas = gasLimit := by
  unfold minerStep
  cases h : exec env.state env.gasPool tx with
  | fail _ _ => exact hinv
  | ok post cost payload =>
    dsimp only
    split
    · rename_i hle
      dsimp only
      omega
    · exact hinv

theorem gasConservationMiner {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (candidates : List Tx) (gasLimit : Nat)
    (hinv : env.gasPool + env.usedGas = gasLimit) :
    (minerRun exec env candidates).gasPool + (minerRun exec env candidates).usedGas = gasLimit := by
  induction candidates generalizing env with
  | nil => exact hinv
  | cons tx rest ih =>
    exact ih (minerStep exec env tx) (gasConservationStep exec env tx gasLimit hinv)

theorem minerCountStep {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (tx : Tx)
    (hcnt : env.tcount = env.receipts.length ∧ env.txs.length = env.receipts.length) :
    (minerStep exec env tx).tcount = (minerStep exec env tx).receipts.length ∧
    (minerStep exec env tx).txs.length = (minerStep exec env tx).receipts.length := by
  unfold minerStep
  cases h : exec env.state env.gasPool tx with
  | fail _ _ => exact hcnt
  | ok post cost payload =>
    dsimp only
    split
    · dsimp only
      simp [hcnt.1, hcnt.2]
    · exact hcnt

theorem minerCountInvariants {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (candidates : List Tx)
    (hcnt : env.tcount = env.receipts.length ∧ env.txs.length = env.receipts.length) :
    (minerRun exec env candidates).tcount = (minerRun exec env candidates).receipts.length ∧
    (minerRun exec env candidates).txs.length = (minerRun exec env candidates).receipts.length := by
  induction candidates generalizing env with
  | nil => exact hcnt
  | cons tx rest ih =>
    exact ih (minerStep exec env tx) (minerCountStep exec env tx hcnt)

/-- Receipt index invariant: receipt `i` records `txIndex = i`. -/
def IndicesSequential {Payload : Type} (rs : List (Receipt Payload)) : Prop :=
  ∀ i (h : i < rs.length), (rs[i]'h).txIndex = i

theorem indicesSequentialStep {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (tx : Tx)
    (ht : env.tcount = env.receipts.length)
    (hseq : IndicesSequential env.receipts) :
    IndicesSequential (minerStep exec env tx).receipts := by
  unfold minerStep
  cases h : exec env.state env.gasPool tx with
  | fail _ _ => exact hseq
  | ok post cost payload =>
    dsimp only
    split
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < env.receipts.length
      · rw [List.getElem_append_left hlt]
        exact hseq i hlt
      · have heq : i = env.receipts.length := by omega
        subst heq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp [ht]
    · exact hseq

theorem indicesSequentialMiner {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (candidates : List Tx)
    (hcnt : env.tcount = env.receipts.length ∧ env.txs.length = env.receipts.length)
    (hseq : IndicesSequential env.receipts) :
    IndicesSequential (minerRun exec env candidates).receipts := by
  induction candidates generalizing env with
  | nil => exact hseq
  | cons tx rest ih =>
    exact ih (minerStep exec env tx) (minerCountStep exec env tx hcnt)
      (indicesSequentialStep exec env tx hcnt.1 hseq)

/-- Every receipt's cumulative gas is bounded by the block's running `usedGas`,
    and the last receipt's cumulative gas equals `usedGas`. -/
def CumulativeGasConsistent {Payload : Type} (usedGas : Nat) (rs : List (Receipt Payload)) : Prop :=
  (∀ r ∈ rs, r.cumulativeGas ≤ usedGas) ∧
  (∀ last, rs.getLast? = some last → last.cumulativeGas = usedGas)

theorem cumulativeGasStep {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (tx : Tx)
    (hcum : CumulativeGasConsistent env.usedGas env.receipts) :
    CumulativeGasConsistent (minerStep exec env tx).usedGas (minerStep exec env tx).receipts := by
  unfold minerStep
  cases h : exec env.state env.gasPool tx with
  | fail _ _ => exact hcum
  | ok post cost payload =>
    dsimp only
    split
    · dsimp only
      constructor
      · intro r hr
        rw [List.mem_append, List.mem_singleton] at hr
        cases hr with
        | inl hmem =>
          have hle := hcum.1 r hmem
          omega
        | inr heq =>
          subst heq
          exact Nat.le_refl _
      · intro last hlast
        simp at hlast
        subst hlast
        rfl
    · exact hcum

theorem cumulativeGasMiner {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (env : CandidateEnv State Tx Payload) (candidates : List Tx)
    (hcum : CumulativeGasConsistent env.usedGas env.receipts) :
    CumulativeGasConsistent (minerRun exec env candidates).usedGas
      (minerRun exec env candidates).receipts := by
  induction candidates generalizing env with
  | nil => exact hcum
  | cons tx rest ih =>
    exact ih (minerStep exec env tx) (cumulativeGasStep exec env tx hcum)

theorem importFoldAppend {State Tx Payload : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (imp : ImportState State Payload) (xs ys : List Tx) :
    importFold exec imp (xs ++ ys) =
      match importFold exec imp xs with
      | none => none
      | some mid => importFold exec mid ys := by
  induction xs generalizing imp with
  | nil => rfl
  | cons tx rest ih =>
    simp only [List.cons_append, importFold]
    cases importStep exec imp tx with
    | none => rfl
    | some imp' => exact ih imp'

private theorem minerImportParityGen {State Tx Payload : Type}
    (minerExec importExec : State → Nat → Tx → StepOutcome State Payload)
    (href : Refines minerExec importExec)
    (s0 : State) (gasLimit : Nat)
    (env : CandidateEnv State Tx Payload) (candidates : List Tx)
    (hcnt : env.tcount = env.receipts.length)
    (hpref : importRun importExec s0 gasLimit env.txs =
      some ⟨env.state, env.gasPool, env.usedGas, env.receipts⟩) :
    let finalEnv := minerRun minerExec env candidates
    importRun importExec s0 gasLimit finalEnv.txs =
      some ⟨finalEnv.state, finalEnv.gasPool, finalEnv.usedGas, finalEnv.receipts⟩ := by
  induction candidates generalizing env with
  | nil => exact hpref
  | cons tx rest ih =>
    dsimp only [minerRun, List.foldl_cons]
    have hstep :
        (minerStep minerExec env tx).tcount = (minerStep minerExec env tx).receipts.length ∧
        importRun importExec s0 gasLimit (minerStep minerExec env tx).txs =
          some ⟨(minerStep minerExec env tx).state,
                (minerStep minerExec env tx).gasPool,
                (minerStep minerExec env tx).usedGas,
                (minerStep minerExec env tx).receipts⟩ := by
      unfold minerStep
      cases hm : minerExec env.state env.gasPool tx with
      | fail _ _ =>
        exact ⟨hcnt, hpref⟩
      | ok post cost payload =>
        dsimp only
        split
        · rename_i hle
          constructor
          · simp [hcnt]
          · unfold importRun at hpref ⊢
            rw [importFoldAppend, hpref]
            have hi := href env.state env.gasPool tx post cost payload hm
            simp [importFold, importStep, hi, hle, hcnt]
        · exact ⟨hcnt, hpref⟩
    exact ih (minerStep minerExec env tx) hstep.1 hstep.2

/-- Main candidate-vs-import parity theorem: for any sequence of candidate
    transactions (with arbitrary interleavings of failing and accepting
    attempts) and any miner execution refining import execution, importing the
    miner's accepted transaction list reproduces the exact post-state,
    remaining gas pool, cumulative gas used and surviving receipt list. -/
theorem minerImportParity {State Tx Payload : Type}
    (minerExec importExec : State → Nat → Tx → StepOutcome State Payload)
    (href : Refines minerExec importExec)
    (s0 : State) (gasLimit : Nat) (candidates : List Tx) :
    let finalEnv := minerRun minerExec (initEnv s0 gasLimit) candidates
    importRun importExec s0 gasLimit finalEnv.txs =
      some ⟨finalEnv.state, finalEnv.gasPool, finalEnv.usedGas, finalEnv.receipts⟩ := by
  exact minerImportParityGen minerExec importExec href s0 gasLimit
    (initEnv s0 gasLimit) candidates rfl rfl

/-! ## Post-Execution `ValidateState` and Beneficiary Frozen-Policy Exclusion -/

structure BlockHeader (Addr Hash : Type) where
  gasLimit : Nat
  gasUsed : Nat
  coinbase : Addr
  bloom : Hash
  receiptHash : Hash
  treeRoots : Hash
  stateRoot : Hash
  deriving DecidableEq, Repr

inductive ValidateError where
  | badGasUsed
  | badBloom
  | badReceiptHash
  | policyCoinbase
  | badTreeRoots
  | badStateRoot
  | executionFailed
  deriving DecidableEq, Repr

structure ValidationOps (State Addr Payload Hash : Type) where
  finalize : State → Addr → State
  deriveBloom : List (Receipt Payload) → Hash
  deriveReceiptHash : List (Receipt Payload) → Hash
  isRegisteredPolicy : State → Addr → Bool
  readTreeRoots : State → Hash
  stateRoot : State → Hash

/-- Exact sequence of post-execution checks in `core/block_validator.go`
    `BlockValidator.ValidateState`. -/
def validateState {State Addr Payload Hash : Type} [DecidableEq Hash]
    (ops : ValidationOps State Addr Payload Hash)
    (header : BlockHeader Addr Hash)
    (postState : State)
    (receipts : List (Receipt Payload))
    (usedGas : Nat) : Except ValidateError Unit :=
  if header.gasUsed ≠ usedGas then .error .badGasUsed
  else if ops.deriveBloom receipts ≠ header.bloom then .error .badBloom
  else if ops.deriveReceiptHash receipts ≠ header.receiptHash then .error .badReceiptHash
  else if ops.isRegisteredPolicy postState header.coinbase then .error .policyCoinbase
  else if ops.readTreeRoots postState ≠ header.treeRoots then .error .badTreeRoots
  else if ops.stateRoot postState ≠ header.stateRoot then .error .badStateRoot
  else .ok ()

/-- Assemble a sealed block header from the miner's finalized execution state. -/
def assembleHeader {State Tx Addr Payload Hash : Type}
    (ops : ValidationOps State Addr Payload Hash)
    (gasLimit : Nat) (coinbase : Addr)
    (finalEnv : CandidateEnv State Tx Payload) : BlockHeader Addr Hash :=
  let finState := ops.finalize finalEnv.state coinbase
  { gasLimit := gasLimit
    gasUsed := finalEnv.usedGas
    coinbase := coinbase
    bloom := ops.deriveBloom finalEnv.receipts
    receiptHash := ops.deriveReceiptHash finalEnv.receipts
    treeRoots := ops.readTreeRoots finState
    stateRoot := ops.stateRoot finState }

/-- Combined block import (`Process` + `Finalize` + `ValidateState`). -/
def processAndValidate {State Tx Addr Payload Hash : Type} [DecidableEq Hash]
    (importExec : State → Nat → Tx → StepOutcome State Payload)
    (ops : ValidationOps State Addr Payload Hash)
    (s0 : State) (header : BlockHeader Addr Hash) (txs : List Tx) :
    Except ValidateError State :=
  match importRun importExec s0 header.gasLimit txs with
  | none => .error .executionFailed
  | some imp =>
    let finState := ops.finalize imp.state header.coinbase
    match validateState ops header finState imp.receipts imp.usedGas with
    | .error e => .error e
    | .ok () => .ok finState

/-- A block assembled by the miner from any candidate sequence passes full
    `Process` + `ValidateState` on import whenever the finalized coinbase is
    not a registered frozen policy. -/
theorem sealedBlockPassesValidateState {State Tx Addr Payload Hash : Type} [DecidableEq Hash]
    (minerExec importExec : State → Nat → Tx → StepOutcome State Payload)
    (href : Refines minerExec importExec)
    (ops : ValidationOps State Addr Payload Hash)
    (s0 : State) (gasLimit : Nat) (coinbase : Addr) (candidates : List Tx)
    (hnotPolicy :
      ops.isRegisteredPolicy
        (ops.finalize (minerRun minerExec (initEnv s0 gasLimit) candidates).state coinbase)
        coinbase = false) :
    let finalEnv := minerRun minerExec (initEnv s0 gasLimit) candidates
    let header := assembleHeader ops gasLimit coinbase finalEnv
    processAndValidate importExec ops s0 header finalEnv.txs =
      .ok (ops.finalize finalEnv.state coinbase) := by
  dsimp only
  unfold processAndValidate
  have hpar := minerImportParity minerExec importExec href s0 gasLimit candidates
  dsimp only at hpar
  simp only [assembleHeader, hpar, validateState, ne_eq, not_true_eq_false, ↓reduceIte, hnotPolicy]
  rfl

/-- Frozen-policy registration monotonicity: once an address is registered as a
    frozen policy, neither valid transaction execution nor block finalization
    can unregister it. -/
structure PolicyMonotone {State Tx Addr Payload Hash : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (ops : ValidationOps State Addr Payload Hash) : Prop where
  stepPreserves :
    ∀ s gp tx post cost payload addr,
      exec s gp tx = .ok post cost payload →
      ops.isRegisteredPolicy s addr = true →
      ops.isRegisteredPolicy post addr = true
  finalizePreserves :
    ∀ s coinbase addr,
      ops.isRegisteredPolicy s addr = true →
      ops.isRegisteredPolicy (ops.finalize s coinbase) addr = true

theorem policyPersistsAcrossImport {State Tx Addr Payload Hash : Type}
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (ops : ValidationOps State Addr Payload Hash)
    (hmono : PolicyMonotone exec ops)
    (imp imp' : ImportState State Payload) (txs : List Tx) (addr : Addr)
    (hreg : ops.isRegisteredPolicy imp.state addr = true)
    (hrun : importFold exec imp txs = some imp') :
    ops.isRegisteredPolicy imp'.state addr = true := by
  induction txs generalizing imp with
  | nil =>
    simp only [importFold, Option.some.injEq] at hrun
    subst hrun
    exact hreg
  | cons tx rest ih =>
    simp only [importFold] at hrun
    cases hs : importStep exec imp tx with
    | none =>
      rw [hs] at hrun
      cases hrun
    | some mid =>
      rw [hs] at hrun
      unfold importStep at hs
      cases he : exec imp.state imp.gasPool tx with
      | fail _ _ =>
        rw [he] at hs
        cases hs
      | ok post cost payload =>
        rw [he] at hs
        dsimp only at hs
        split at hs
        · simp only [Option.some.injEq] at hs
          subst hs
          exact ih _ (hmono.stepPreserves imp.state imp.gasPool tx post cost payload addr he hreg) hrun
        · cases hs

/-- Even if gasUsed, bloom, receiptHash, treeRoots and stateRoot all match
    perfectly, a registered frozen policy coinbase is unconditionally rejected
    with `ErrPolicyCoinbase`. -/
theorem policyCoinbaseRejectsEvenWithMatchingRoots {State Addr Payload Hash : Type}
    [DecidableEq Hash]
    (ops : ValidationOps State Addr Payload Hash)
    (header : BlockHeader Addr Hash) (postState : State)
    (receipts : List (Receipt Payload)) (usedGas : Nat)
    (hgas : header.gasUsed = usedGas)
    (hbloom : ops.deriveBloom receipts = header.bloom)
    (hrcpt : ops.deriveReceiptHash receipts = header.receiptHash)
    (hpol : ops.isRegisteredPolicy postState header.coinbase = true) :
    validateState ops header postState receipts usedGas = .error .policyCoinbase := by
  simp [validateState, hgas, hbloom, hrcpt, hpol]

/-- Pre-existing frozen policy exclusion: if `header.coinbase` was already
    registered before the block, `ValidateState` refuses the block for any
    transaction sequence (returning `ErrPolicyCoinbase` whenever header
    gas/bloom/receipts match). -/
theorem rejectPreExistingPolicyCoinbase {State Tx Addr Payload Hash : Type} [DecidableEq Hash]
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (ops : ValidationOps State Addr Payload Hash)
    (hmono : PolicyMonotone exec ops)
    (s0 : State) (header : BlockHeader Addr Hash) (txs : List Tx)
    (imp : ImportState State Payload)
    (hpre : ops.isRegisteredPolicy s0 header.coinbase = true)
    (hrun : importRun exec s0 header.gasLimit txs = some imp)
    (hgas : header.gasUsed = imp.usedGas)
    (hbloom : ops.deriveBloom imp.receipts = header.bloom)
    (hrcpt : ops.deriveReceiptHash imp.receipts = header.receiptHash) :
    processAndValidate exec ops s0 header txs = .error .policyCoinbase := by
  have hpost : ops.isRegisteredPolicy imp.state header.coinbase = true :=
    policyPersistsAcrossImport exec ops hmono ⟨s0, header.gasLimit, 0, []⟩ imp txs
      header.coinbase hpre hrun
  have hfin : ops.isRegisteredPolicy (ops.finalize imp.state header.coinbase) header.coinbase = true :=
    hmono.finalizePreserves imp.state header.coinbase header.coinbase hpost
  unfold processAndValidate
  rw [hrun]
  dsimp only
  rw [policyCoinbaseRejectsEvenWithMatchingRoots ops header _ imp.receipts imp.usedGas
    hgas hbloom hrcpt hfin]

/-- Freshly registered same-block frozen policy exclusion: even when
    `header.coinbase` was NOT registered before the block, if any transaction
    in the block registers it as a frozen policy, post-execution `ValidateState`
    catches it and refuses the block with `ErrPolicyCoinbase`. -/
theorem rejectFreshlyRegisteredPolicyCoinbase {State Tx Addr Payload Hash : Type}
    [DecidableEq Hash]
    (exec : State → Nat → Tx → StepOutcome State Payload)
    (ops : ValidationOps State Addr Payload Hash)
    (hmono : PolicyMonotone exec ops)
    (s0 : State) (header : BlockHeader Addr Hash)
    (prefixTxs suffixTxs : List Tx) (regTx : Tx)
    (imp : ImportState State Payload)
    (hregisters :
      ∀ s gp post cost payload,
        exec s gp regTx = .ok post cost payload →
        ops.isRegisteredPolicy post header.coinbase = true)
    (hrun : importRun exec s0 header.gasLimit (prefixTxs ++ regTx :: suffixTxs) = some imp)
    (hgas : header.gasUsed = imp.usedGas)
    (hbloom : ops.deriveBloom imp.receipts = header.bloom)
    (hrcpt : ops.deriveReceiptHash imp.receipts = header.receiptHash) :
    processAndValidate exec ops s0 header (prefixTxs ++ regTx :: suffixTxs) =
      .error .policyCoinbase := by
  have hrun' := hrun
  unfold importRun at hrun'
  rw [importFoldAppend] at hrun'
  cases hp : importFold exec ⟨s0, header.gasLimit, 0, []⟩ prefixTxs with
  | none =>
    rw [hp] at hrun'
    cases hrun'
  | some mid =>
    rw [hp] at hrun'
    simp only [importFold] at hrun'
    cases hr : importStep exec mid regTx with
    | none =>
      rw [hr] at hrun'
      cases hrun'
    | some afterReg =>
      rw [hr] at hrun'
      have hregTrue : ops.isRegisteredPolicy afterReg.state header.coinbase = true := by
        unfold importStep at hr
        cases he : exec mid.state mid.gasPool regTx with
        | fail _ _ =>
          rw [he] at hr
          cases hr
        | ok post cost payload =>
          rw [he] at hr
          dsimp only at hr
          split at hr
          · simp only [Option.some.injEq] at hr
            subst hr
            exact hregisters mid.state mid.gasPool post cost payload he
          · cases hr
      have hpost : ops.isRegisteredPolicy imp.state header.coinbase = true :=
        policyPersistsAcrossImport exec ops hmono afterReg imp suffixTxs
          header.coinbase hregTrue hrun'
      have hfin :
          ops.isRegisteredPolicy (ops.finalize imp.state header.coinbase) header.coinbase = true :=
        hmono.finalizePreserves imp.state header.coinbase header.coinbase hpost
      unfold processAndValidate
      rw [hrun]
      dsimp only
      rw [policyCoinbaseRejectsEvenWithMatchingRoots ops header _ imp.receipts imp.usedGas
        hgas hbloom hrcpt hfin]

end Ghost.Miner

#print axioms Ghost.Miner.refinesSelf
#print axioms Ghost.Miner.layoutCandidateGuards
#print axioms Ghost.Miner.failedCandidateRestoresAll
#print axioms Ghost.Miner.gasOverflowRestoresAll
#print axioms Ghost.Miner.gasConservationStep
#print axioms Ghost.Miner.gasConservationMiner
#print axioms Ghost.Miner.minerCountStep
#print axioms Ghost.Miner.minerCountInvariants
#print axioms Ghost.Miner.indicesSequentialStep
#print axioms Ghost.Miner.indicesSequentialMiner
#print axioms Ghost.Miner.cumulativeGasStep
#print axioms Ghost.Miner.cumulativeGasMiner
#print axioms Ghost.Miner.importFoldAppend
#print axioms Ghost.Miner.minerImportParity
#print axioms Ghost.Miner.sealedBlockPassesValidateState
#print axioms Ghost.Miner.policyPersistsAcrossImport
#print axioms Ghost.Miner.policyCoinbaseRejectsEvenWithMatchingRoots
#print axioms Ghost.Miner.rejectPreExistingPolicyCoinbase
#print axioms Ghost.Miner.rejectFreshlyRegisteredPolicyCoinbase
