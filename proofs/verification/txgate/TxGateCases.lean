import TxGateRows

namespace Ghost.TxGate

def initialCheckerState : CheckerState :=
  { balances := fun _ => 0, unverifiable := false }

def initialFactoryState : FactoryState :=
  { registered := [] }

def sampleValidCheckerReq : CheckerRequest :=
  ⟨.staticCall, 0, true, 1, 1, nodePreimageInputSize, nodeStatementPreimage, 1000000, .accepted⟩

def samplePanicCheckerReq : CheckerRequest :=
  { sampleValidCheckerReq with verifier := .verifierPanic }

def sampleValidFactoryReq : FactoryRequest :=
  ⟨.call, 0, false, 57, true, 0x1aae637cc5d0089d94430c80a945540cb35d2ab1, false, [], false, true, true⟩

def parseCodeOf (r : SigVerifyParseResult) : Nat :=
  match r with
  | .ok _ _ => 0
  | .errShort => 1
  | .errScheme => 2
  | .errContext => 3

def modelTxTypeRow (row : Nat × Bool × Bool) : Bool :=
  let (t, admitted, isSecp) := row
  admittedTxType t == admitted &&
    (checkTxType t == .secp256k1Refused) == isSecp

def modelSchemeRow (row : Nat × Bool × Nat × Nat × Nat × Nat) : Bool :=
  let (s, ok, pk, sig, vg, canon) := row
  let sizesMatch :=
    match schemeSizes s with
    | none => !ok && pk == 0 && sig == 0
    | some (p, g) => ok && pk == p && sig == g
  sizesMatch && accountTxVerifyGas s == vg && canonicalScheme s == canon

def modelSunsetRow (row : Option Nat × Nat × Nat × Bool) : Bool :=
  let (sunset, height, scheme, admitted) := row
  schemeAdmittedAt sunset height scheme == admitted

def modelRevealRow (row : Nat × Nat × Bool × Option RevealLayout × Nat) : Bool :=
  let (envLen, ver, tagZero, dec, gas) := row
  let modelDec := decodeReveal envLen ver tagZero
  let modelGas :=
    match modelDec with
    | none => 0
    | some .v1 => revealGas nodeGhostRevealV1PayloadSize
    | some .v2 => revealGas nodeGhostRevealPayloadSize
  modelDec == dec && modelGas == gas

def modelSigVerifyRow (row : Nat × List Nat × Nat × Nat) : Bool :=
  let (scheme, ctx, code, reqGas) := row
  let res := parseSigVerify scheme ctx.length
    nodeGhostMLDSA44PublicKeySize nodeGhostMLDSA44SignatureSize 32 ctx
  let expectedGas :=
    match res with
    | .ok _ msgLen => sigVerifyRequiredGas msgLen
    | _ => 0
  parseCodeOf res == code && expectedGas == reqGas

def modelCheckerRow (row : CheckerRequest × Option Nat × Nat × CheckerOutcome × Bool) : Bool :=
  let (req, ret, gasLeft, outcome, unv) := row
  let res := evalStatementChecker req initialCheckerState
  res.ret == ret && res.gasLeft == gasLeft &&
    res.outcome == outcome && res.state.unverifiable == unv

def modelFactoryRow (row : FactoryRequest × FactoryOutcome × Bool) : Bool :=
  let (req, outcome, registered) := row
  let res := evalPolicyFactory req initialFactoryState
  res.outcome == outcome && res.registered == registered

def modelReservedRow (row : Nat × Bool) : Bool :=
  let (addr, res) := row
  isReservedAddress addr == res

theorem observedTxTypesMatch :
    observedTxTypes.length = 13 ∧
    observedTypedBytesChecked = 128 ∧
    observedSetCodeDecodeRefused = true ∧
    observedNonAccountSendersRefused = 12 ∧
    observedTxTypes.all modelTxTypeRow = true := by
  decide

theorem observedSchemesMatch :
    observedSchemesChecked = 65536 ∧
    observedSchemes.length = 7 ∧
    observedRescueIdentityMatches = true ∧
    observedSchemes.all modelSchemeRow = true := by
  decide

theorem observedSunsetMatch :
    observedSunset.length = 36 ∧
    observedSunset.all modelSunsetRow = true := by
  decide

theorem observedRevealsAndHashMatch :
    observedSigHashSeparated = true ∧
    observedReveals.length = 6 ∧
    observedReveals.all modelRevealRow = true := by
  decide

theorem observedSigVerifyMatch :
    observedSigVerify.length = 10 ∧
    observedSigVerifyLiveValid = true ∧
    observedSigVerify.all modelSigVerifyRow = true := by
  decide

theorem observedCheckerMatch :
    observedChecker.length = 13 ∧
    observedCheckerBalancesPreserved = true ∧
    observedCheckerSticky = true ∧
    observedChecker.all modelCheckerRow = true := by
  decide

theorem observedFactoryMatch :
    observedFactory.length = 11 ∧
    observedFactory.all modelFactoryRow = true := by
  decide

theorem observedReservedMatch :
    observedReserved.length = 13 ∧
    observedReserved.all modelReservedRow = true := by
  decide

end Ghost.TxGate

#print axioms Ghost.TxGate.observedTxTypesMatch
#print axioms Ghost.TxGate.observedSchemesMatch
#print axioms Ghost.TxGate.observedSunsetMatch
#print axioms Ghost.TxGate.observedRevealsAndHashMatch
#print axioms Ghost.TxGate.observedSigVerifyMatch
#print axioms Ghost.TxGate.observedCheckerMatch
#print axioms Ghost.TxGate.observedFactoryMatch
#print axioms Ghost.TxGate.observedReservedMatch
