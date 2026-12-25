import TxGateLayout

namespace Ghost.TxGate

-- Precompile 0x51: signature verify.

def hasPrefix : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && hasPrefix as bs

def sigVerifySizes (s : Nat) : Option (Nat × Nat) :=
  if s == nodeGhostSchemeMLDSA44Rescue || s == nodeGhostSchemeSLHDSARescue then none
  else if s == nodeGhostSchemeMLDSA44 then
    some (nodeGhostMLDSA44PublicKeySize, nodeGhostMLDSA44SignatureSize)
  else none

def sigVerifyContextAllowed (ctx : List Nat) : Bool :=
  !hasPrefix nodeSignatureVerifyTxContextPrefix ctx

inductive SigVerifyParseResult where
  | ok (scheme : Nat) (msgLen : Nat)
  | errShort
  | errScheme
  | errContext
deriving DecidableEq, Repr

def parseSigVerify (scheme ctxLen pkLen sigLen msgLen : Nat) (ctx : List Nat) :
    SigVerifyParseResult :=
  match sigVerifySizes scheme with
  | none => .errScheme
  | some (wantPk, wantSig) =>
    if ctx.length != ctxLen || pkLen != wantPk || sigLen != wantSig then .errShort
    else if hasPrefix nodeSignatureVerifyTxContextPrefix ctx then .errContext
    else .ok scheme msgLen

def sigVerifyRequiredGas (msgLen : Nat) : Nat :=
  nodeAccountTxVerifyGasMLDSA44 + ((msgLen + 31) / 32) * nodeSigVerifyWordGas

-- Precompile 0x61: statement checker.

inductive CallOp where
  | call
  | staticCall
  | callCode
  | delegateCall
deriving DecidableEq, Repr

inductive VerifierAnswer where
  | accepted
  | rejected
  | noVerifier
  | unsupported
  | verifierPanic
deriving DecidableEq, Repr

structure CheckerRequest where
  op : CallOp
  value : Nat
  callerFrozen : Bool
  chainID : Nat
  genesis : Nat
  inputLen : Nat
  stmtCode : Nat
  gas : Nat
  verifier : VerifierAnswer
deriving DecidableEq, Repr

structure CheckerState where
  balances : Nat → Nat
  unverifiable : Bool

inductive CheckerOutcome where
  | ok
  | outOfGas
  | reverted
deriving DecidableEq, Repr

structure CheckerResult where
  ret : Option Nat
  gasLeft : Nat
  outcome : CheckerOutcome
  state : CheckerState

def statementCheckerGas (n : Nat) : Nat :=
  nodePreimageVerifyGas + nodeStatementCheckerWordGas * ((n + 31) / 32)

def evalStatementChecker (req : CheckerRequest) (st : CheckerState) : CheckerResult :=
  if req.gas < statementCheckerGas req.inputLen then
    { ret := none, gasLeft := 0, outcome := .outOfGas, state := st }
  else if (req.op != .call && req.op != .staticCall) || req.value != 0 then
    { ret := none, gasLeft := req.gas - statementCheckerGas req.inputLen,
      outcome := .reverted, state := st }
  else if !req.callerFrozen then
    { ret := none, gasLeft := req.gas - statementCheckerGas req.inputLen,
      outcome := .reverted, state := st }
  else if req.chainID == 0 || req.inputLen != nodePreimageInputSize ||
          req.stmtCode != nodeStatementPreimage || req.genesis == 0 then
    { ret := none, gasLeft := req.gas - statementCheckerGas req.inputLen,
      outcome := .reverted, state := st }
  else
    match req.verifier with
    | .accepted =>
      { ret := some 1, gasLeft := req.gas - statementCheckerGas req.inputLen,
        outcome := .ok, state := st }
    | .rejected =>
      { ret := some 0, gasLeft := req.gas - statementCheckerGas req.inputLen,
        outcome := .ok, state := st }
    | .noVerifier | .unsupported | .verifierPanic =>
      { ret := none, gasLeft := 0, outcome := .reverted,
        state := { st with unverifiable := true } }

def runStatementChecks (reqs : List CheckerRequest) (st : CheckerState) : CheckerState :=
  reqs.foldl (fun s r => (evalStatementChecker r s).state) st

def txValidAfterChecks (st : CheckerState) : Bool :=
  !st.unverifiable

-- Native 0x62: policy factory.

def bytesToNat (bs : List Nat) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b) 0

def ghostSystemHigh : Nat :=
  0x67686f737400000000000000000000000000

def isReservedAddress (addr : Nat) : Bool :=
  decide (addr < 0x10000) || decide (addr / 0x10000 = ghostSystemHigh)

def constructorForbidden (op : Nat) : Bool :=
  nodeFrozenOpcodes.contains op || nodeConstructorOpcodes.contains op

def constructorRunsClean (ops : List Nat) : Bool :=
  ops.all (fun op => !constructorForbidden op)

structure FactoryState where
  registered : List Nat
deriving DecidableEq, Repr

structure FactoryRequest where
  op : CallOp
  value : Nat
  readOnly : Bool
  inputLen : Nat
  hasGas : Bool
  derivedAddr : Nat
  collision : Bool
  ctorOps : List Nat
  ctorReverted : Bool
  codeValid : Bool
  codeDepositGasOk : Bool
deriving DecidableEq, Repr

inductive FactoryOutcome where
  | ok
  | errFactoryCall
  | errFactoryValue
  | errWriteProtection
  | errShortInput
  | errOutOfGas
  | errReservedAddress
  | errCollision
  | errFrozenOpcode
  | errCtorReverted
  | errInvalidCode
  | errCodeDepositGas
deriving DecidableEq, Repr

structure FactoryResult where
  outcome : FactoryOutcome
  registered : Bool
  state : FactoryState
deriving DecidableEq, Repr

def evalPolicyFactory (req : FactoryRequest) (st : FactoryState) : FactoryResult :=
  if req.op != .call then
    { outcome := .errFactoryCall, registered := false, state := st }
  else if req.value != 0 then
    { outcome := .errFactoryValue, registered := false, state := st }
  else if req.readOnly then
    { outcome := .errWriteProtection, registered := false, state := st }
  else if req.inputLen < 32 then
    { outcome := .errShortInput, registered := false, state := st }
  else if !req.hasGas then
    { outcome := .errOutOfGas, registered := false, state := st }
  else if isReservedAddress req.derivedAddr then
    { outcome := .errReservedAddress, registered := false, state := st }
  else if req.collision then
    { outcome := .errCollision, registered := false, state := st }
  else if !constructorRunsClean req.ctorOps then
    { outcome := .errFrozenOpcode, registered := false, state := st }
  else if req.ctorReverted then
    { outcome := .errCtorReverted, registered := false, state := st }
  else if !req.codeValid then
    { outcome := .errInvalidCode, registered := false, state := st }
  else if !req.codeDepositGasOk then
    { outcome := .errCodeDepositGas, registered := false, state := st }
  else
    { outcome := .ok, registered := true,
      state := { registered := req.derivedAddr :: st.registered } }

-- Precompile 0x51 theorems.

theorem hasPrefixAppend (p s : List Nat) :
    hasPrefix p (p ++ s) = true := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [hasPrefix, ih]

theorem sigVerifyOnlyMLDSA44 (s : Nat) :
    (sigVerifySizes s).isSome = true ↔ s = nodeGhostSchemeMLDSA44 := by
  unfold sigVerifySizes
  simp only [nodeGhostSchemeMLDSA44, nodeGhostSchemeMLDSA44Rescue,
    nodeGhostSchemeSLHDSARescue]
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    constructor
    · intro hf; cases hf
    · intro hs; omega
  · split <;> simp_all

theorem sigVerifyMatchesAst :
    nodeSigVerifyAcceptedSchemes = [nodeGhostSchemeMLDSA44] ∧
    sigVerifySizes nodeGhostSchemeSLHDSA = none ∧
    sigVerifySizes nodeGhostSchemeMLDSA44Rescue = none ∧
    sigVerifySizes nodeGhostSchemeSLHDSARescue = none := by
  decide

theorem sigVerifyRefusesTxPrefix (suffix : List Nat) (pkLen sigLen msgLen : Nat)
    (hpk : pkLen = nodeGhostMLDSA44PublicKeySize)
    (hsig : sigLen = nodeGhostMLDSA44SignatureSize) :
    parseSigVerify nodeGhostSchemeMLDSA44
      (nodeSignatureVerifyTxContextPrefix ++ suffix).length
      pkLen sigLen msgLen (nodeSignatureVerifyTxContextPrefix ++ suffix) = .errContext := by
  simp [parseSigVerify, sigVerifySizes, hpk, hsig, hasPrefixAppend,
    nodeGhostSchemeMLDSA44, nodeGhostSchemeMLDSA44Rescue, nodeGhostSchemeSLHDSARescue]

theorem sigVerifyNeverAdmitsTxPrefix (s ctxLen pkLen sigLen msgLen : Nat) (suffix : List Nat) :
    parseSigVerify s ctxLen pkLen sigLen msgLen
      (nodeSignatureVerifyTxContextPrefix ++ suffix) ≠ .ok s msgLen := by
  unfold parseSigVerify
  cases hs : sigVerifySizes s with
  | none => intro h; cases h
  | some p =>
    simp only [hasPrefixAppend, ↓reduceIte]
    split <;> intro h <;> cases h

theorem sigVerifyRefusesAccountTxContext (pkLen sigLen msgLen : Nat)
    (hpk : pkLen = nodeGhostMLDSA44PublicKeySize)
    (hsig : sigLen = nodeGhostMLDSA44SignatureSize) :
    sigVerifyContextAllowed nodeGhostAccountTxContext = false ∧
    parseSigVerify nodeGhostSchemeMLDSA44 nodeGhostAccountTxContext.length
      pkLen sigLen msgLen nodeGhostAccountTxContext = .errContext := by
  have hpre : hasPrefix nodeSignatureVerifyTxContextPrefix nodeGhostAccountTxContext = true := by
    decide
  refine ⟨by simp [sigVerifyContextAllowed, hpre], ?_⟩
  simp [parseSigVerify, sigVerifySizes, hpk, hsig, hpre,
    nodeGhostSchemeMLDSA44, nodeGhostSchemeMLDSA44Rescue, nodeGhostSchemeSLHDSARescue]

-- Precompile 0x61 theorems.

theorem checkerAstVerified :
    nodeStatementCheckerAddress = 0x61 ∧
    nodeStatementPreimage = 0x06 ∧
    nodePreimageInputSize = 1411169 ∧
    statementCheckerGas nodePreimageInputSize = 562300 ∧
    nodeCheckerGasBeforeVerify = true ∧
    nodePanicBranchFailClosed = true ∧
    nodePanicStickyGuard = true ∧
    nodePanicZeroGasLeft = true ∧
    nodePanicEmptyReturn = true ∧
    nodePreimageWrapsPanic = true ∧
    nodeUnverifiableSentinels = 3 := by
  decide

theorem checkerChargesGasFirst (req : CheckerRequest) (st : CheckerState)
    (hlow : req.gas < statementCheckerGas req.inputLen) :
    (evalStatementChecker req st).outcome = .outOfGas ∧
    (evalStatementChecker req st).gasLeft = 0 ∧
    (evalStatementChecker req st).ret = none := by
  simp [evalStatementChecker, hlow]

theorem checkerAlwaysChargesCost (req : CheckerRequest) (st : CheckerState)
    (henough : statementCheckerGas req.inputLen ≤ req.gas) :
    (evalStatementChecker req st).gasLeft ≤ req.gas - statementCheckerGas req.inputLen := by
  have hnot : ¬ (req.gas < statementCheckerGas req.inputLen) := Nat.not_lt.mpr henough
  unfold evalStatementChecker
  simp only [hnot, ↓reduceIte]
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · cases req.verifier <;> simp

theorem checkerRequiresFrozen (req : CheckerRequest) (st : CheckerState)
    (hnf : req.callerFrozen = false) :
    (evalStatementChecker req st).ret = none ∧
    (evalStatementChecker req st).outcome ≠ .ok := by
  unfold evalStatementChecker
  split
  · simp
  · split
    · simp
    · simp [hnf]

theorem checkerRequiresZeroValue (req : CheckerRequest) (st : CheckerState)
    (hnz : req.value ≠ 0) :
    (evalStatementChecker req st).ret = none ∧
    (evalStatementChecker req st).outcome ≠ .ok := by
  unfold evalStatementChecker
  split
  · simp
  · have hcond : ((req.op != .call && req.op != .staticCall) || req.value != 0) = true := by
      simp [hnz]
    simp [hcond]

theorem checkerRequiresCallOrStatic (req : CheckerRequest) (st : CheckerState)
    (h1 : req.op ≠ .call) (h2 : req.op ≠ .staticCall) :
    (evalStatementChecker req st).ret = none ∧
    (evalStatementChecker req st).outcome ≠ .ok := by
  unfold evalStatementChecker
  split
  · simp
  · have hcond : ((req.op != .call && req.op != .staticCall) || req.value != 0) = true := by
      cases hop : req.op <;> simp_all
    simp [hcond]

theorem checkerSoleStatementCode (req : CheckerRequest) (st : CheckerState)
    (hok : (evalStatementChecker req st).outcome = .ok) :
    req.stmtCode = nodeStatementPreimage ∧ req.inputLen = nodePreimageInputSize := by
  unfold evalStatementChecker at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · rename_i _ _ _ hvalid
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or] at hvalid
          exact ⟨Classical.byContradiction hvalid.1.2,
                 Classical.byContradiction hvalid.1.1.2⟩

theorem checkerBalancesUnchanged (req : CheckerRequest) (st : CheckerState) :
    (evalStatementChecker req st).state.balances = st.balances := by
  unfold evalStatementChecker
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · cases req.verifier <;> rfl

theorem checkerPanicFailsClosed (req : CheckerRequest) (st : CheckerState)
    (hgas : statementCheckerGas req.inputLen ≤ req.gas)
    (hop : req.op = .call ∨ req.op = .staticCall)
    (hval : req.value = 0)
    (hfrozen : req.callerFrozen = true)
    (hchain : req.chainID ≠ 0)
    (hgen : req.genesis ≠ 0)
    (hlen : req.inputLen = nodePreimageInputSize)
    (hcode : req.stmtCode = nodeStatementPreimage)
    (hver : req.verifier = .verifierPanic ∨ req.verifier = .unsupported ∨
            req.verifier = .noVerifier) :
    (evalStatementChecker req st).state.unverifiable = true ∧
    (evalStatementChecker req st).ret = none ∧
    (evalStatementChecker req st).ret ≠ some 0 ∧
    (evalStatementChecker req st).gasLeft = 0 ∧
    (evalStatementChecker req st).outcome = .reverted := by
  have hnot : ¬ (req.gas < statementCheckerGas req.inputLen) := Nat.not_lt.mpr hgas
  have hopCond : ((req.op != .call && req.op != .staticCall) || req.value != 0) = false := by
    rcases hop with hop | hop <;> simp [hop, hval]
  have hdomCond : (req.chainID == 0 || req.inputLen != nodePreimageInputSize ||
      req.stmtCode != nodeStatementPreimage || req.genesis == 0) = false := by
    simp [hchain, hlen, hcode, hgen]
  rcases hver with hv | hv | hv <;>
    simp [evalStatementChecker, hnot, hopCond, hfrozen, hdomCond, hv]

theorem checkerUnverifiableSticky (req : CheckerRequest) (st : CheckerState)
    (hu : st.unverifiable = true) :
    (evalStatementChecker req st).state.unverifiable = true := by
  unfold evalStatementChecker
  split
  · exact hu
  · split
    · exact hu
    · split
      · exact hu
      · split
        · exact hu
        · cases req.verifier
          · exact hu
          · exact hu
          · rfl
          · rfl
          · rfl

theorem checkerUnverifiableStickyList (reqs : List CheckerRequest) (st : CheckerState)
    (hu : st.unverifiable = true) :
    (runStatementChecks reqs st).unverifiable = true ∧
    txValidAfterChecks (runStatementChecks reqs st) = false := by
  suffices h : (runStatementChecks reqs st).unverifiable = true by
    exact ⟨h, by simp [txValidAfterChecks, h]⟩
  induction reqs generalizing st with
  | nil => exact hu
  | cons r rs ih =>
    simp only [runStatementChecks, List.foldl_cons]
    exact ih _ (checkerUnverifiableSticky r st hu)

-- Native 0x62 theorems.

theorem factoryRequiresWritableZeroCall (req : FactoryRequest) (st : FactoryState)
    (hreg : (evalPolicyFactory req st).registered = true) :
    req.op = .call ∧ req.value = 0 ∧ req.readOnly = false := by
  unfold evalPolicyFactory at hreg
  split at hreg
  · cases hreg
  · rename_i hop
    split at hreg
    · cases hreg
    · rename_i hval
      split at hreg
      · cases hreg
      · rename_i hro
        simp only [bne_iff_ne, ne_eq] at hop hval
        simp only [Bool.not_eq_true] at hro
        exact ⟨Classical.byContradiction hop, Classical.byContradiction hval, hro⟩

theorem factoryRefusesNonCall (req : FactoryRequest) (st : FactoryState)
    (hnc : req.op ≠ .call) :
    (evalPolicyFactory req st).outcome = .errFactoryCall ∧
    (evalPolicyFactory req st).registered = false ∧
    (evalPolicyFactory req st).state = st := by
  simp [evalPolicyFactory, hnc]

theorem factoryRefusesValue (req : FactoryRequest) (st : FactoryState)
    (hop : req.op = .call) (hval : req.value ≠ 0) :
    (evalPolicyFactory req st).outcome = .errFactoryValue ∧
    (evalPolicyFactory req st).registered = false ∧
    (evalPolicyFactory req st).state = st := by
  simp [evalPolicyFactory, hop, hval]

theorem factoryRefusesReadOnly (req : FactoryRequest) (st : FactoryState)
    (hop : req.op = .call) (hval : req.value = 0) (hro : req.readOnly = true) :
    (evalPolicyFactory req st).outcome = .errWriteProtection ∧
    (evalPolicyFactory req st).registered = false ∧
    (evalPolicyFactory req st).state = st := by
  simp [evalPolicyFactory, hop, hval, hro]

theorem factoryRefusesReserved (req : FactoryRequest) (st : FactoryState)
    (hres : isReservedAddress req.derivedAddr = true) :
    (evalPolicyFactory req st).registered = false ∧
    (evalPolicyFactory req st).state = st := by
  suffices ∀ r, r = evalPolicyFactory req st → r.registered = false ∧ r.state = st from
    this _ rfl
  intro r hr
  unfold evalPolicyFactory at hr
  split at hr
  · subst hr; exact ⟨rfl, rfl⟩
  · split at hr
    · subst hr; exact ⟨rfl, rfl⟩
    · split at hr
      · subst hr; exact ⟨rfl, rfl⟩
      · split at hr
        · subst hr; exact ⟨rfl, rfl⟩
        · split at hr
          · subst hr; exact ⟨rfl, rfl⟩
          · subst hr; exact ⟨rfl, rfl⟩

theorem ghostSystemHighMatchesPrefix :
    ghostSystemHigh = bytesToNat nodeGhostSystemPrefix * 2 ^ 104 := by
  decide

theorem reservedCoversPrecompiles (addr : Nat) (hlt : addr < 0x10000) :
    isReservedAddress addr = true := by
  simp [isReservedAddress, hlt]

theorem reservedCoversSystemAccounts :
    isReservedAddress nodeSignatureVerifyAddress = true ∧
    isReservedAddress nodeEscrowNativeAddress = true ∧
    isReservedAddress nodeStatementCheckerAddress = true ∧
    isReservedAddress nodePolicyFactoryAddress = true ∧
    isReservedAddress nodePolicyRegistryAccount = true ∧
    isReservedAddress nodeEscrowAccount = true ∧
    isReservedAddress nodeActionCallerAddress = true ∧
    isReservedAddress nodeCommitEntryAddress = true ∧
    isReservedAddress nodePrivTotalsAccount = true ∧
    isReservedAddress nodeDataCommitEntryAddress = true ∧
    isReservedAddress nodeGhostKeyRegistryAccount = true := by
  decide

theorem constructorForbidsExternalCalls :
    constructorForbidden codeCALL = true ∧
    constructorForbidden codeCALLCODE = true ∧
    constructorForbidden codeDELEGATECALL = true ∧
    constructorForbidden codeSTATICCALL = true ∧
    constructorForbidden codeCREATE = true ∧
    constructorForbidden codeCREATE2 = true ∧
    constructorForbidden codeSELFDESTRUCT = true := by
  decide

theorem constructorHaltsOnForbidden (ops : List Nat)
    (hbad : ∃ op ∈ ops, constructorForbidden op = true) :
    constructorRunsClean ops = false := by
  obtain ⟨op, hmem, hforb⟩ := hbad
  unfold constructorRunsClean
  cases hall : ops.all (fun x => !constructorForbidden x)
  · rfl
  · rw [List.all_eq_true] at hall
    have h := hall op hmem
    simp [hforb] at h

theorem factoryRegistersOnlyOnSuccess (req : FactoryRequest) (st : FactoryState) :
    ((evalPolicyFactory req st).registered = true ↔ (evalPolicyFactory req st).outcome = .ok) ∧
    ((evalPolicyFactory req st).outcome ≠ .ok → (evalPolicyFactory req st).state = st) := by
  unfold evalPolicyFactory
  by_cases h1 : (req.op != .call) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (req.value != 0) = true
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : req.readOnly = true
      · simp [h3]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : req.inputLen < 32
        · simp [h4]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : (!req.hasGas) = true
          · simp [h5]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : isReservedAddress req.derivedAddr = true
            · simp [h6]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : req.collision = true
              · simp [h7]
              · simp only [h7, Bool.false_eq_true, ↓reduceIte]
                by_cases h8 : (!constructorRunsClean req.ctorOps) = true
                · simp [h8]
                · simp only [h8, Bool.false_eq_true, ↓reduceIte]
                  by_cases h9 : req.ctorReverted = true
                  · simp [h9]
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte]
                    by_cases h10 : (!req.codeValid) = true
                    · simp [h10]
                    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
                      by_cases h11 : (!req.codeDepositGasOk) = true <;> simp [h11]

theorem distinctPrecompileAddresses :
    [nodeSignatureVerifyAddress, nodeEscrowNativeAddress,
      nodeStatementCheckerAddress, nodePolicyFactoryAddress].Nodup := by
  decide

end Ghost.TxGate

#print axioms Ghost.TxGate.hasPrefixAppend
#print axioms Ghost.TxGate.sigVerifyOnlyMLDSA44
#print axioms Ghost.TxGate.sigVerifyMatchesAst
#print axioms Ghost.TxGate.sigVerifyRefusesTxPrefix
#print axioms Ghost.TxGate.sigVerifyNeverAdmitsTxPrefix
#print axioms Ghost.TxGate.sigVerifyRefusesAccountTxContext
#print axioms Ghost.TxGate.checkerAstVerified
#print axioms Ghost.TxGate.checkerChargesGasFirst
#print axioms Ghost.TxGate.checkerAlwaysChargesCost
#print axioms Ghost.TxGate.checkerRequiresFrozen
#print axioms Ghost.TxGate.checkerRequiresZeroValue
#print axioms Ghost.TxGate.checkerRequiresCallOrStatic
#print axioms Ghost.TxGate.checkerSoleStatementCode
#print axioms Ghost.TxGate.checkerBalancesUnchanged
#print axioms Ghost.TxGate.checkerPanicFailsClosed
#print axioms Ghost.TxGate.checkerUnverifiableSticky
#print axioms Ghost.TxGate.checkerUnverifiableStickyList
#print axioms Ghost.TxGate.factoryRequiresWritableZeroCall
#print axioms Ghost.TxGate.factoryRefusesNonCall
#print axioms Ghost.TxGate.factoryRefusesValue
#print axioms Ghost.TxGate.factoryRefusesReadOnly
#print axioms Ghost.TxGate.factoryRefusesReserved
#print axioms Ghost.TxGate.ghostSystemHighMatchesPrefix
#print axioms Ghost.TxGate.reservedCoversPrecompiles
#print axioms Ghost.TxGate.reservedCoversSystemAccounts
#print axioms Ghost.TxGate.constructorForbidsExternalCalls
#print axioms Ghost.TxGate.constructorHaltsOnForbidden
#print axioms Ghost.TxGate.factoryRegistersOnlyOnSuccess
#print axioms Ghost.TxGate.distinctPrecompileAddresses
