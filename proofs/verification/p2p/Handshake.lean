import P2PLayout

namespace Ghost.P2P.Handshake

open Ghost.P2P

inductive Role where
  | initiator
  | responder
deriving DecidableEq, Repr

inductive Direction where
  | initToResp
  | respToInit
deriving DecidableEq, Repr

structure Transcript where
  tag : String
  initX25519 : Nat
  encapKey : Nat
  respX25519 : Nat
  ciphertext : Nat
deriving DecidableEq, Repr

structure KeyExchange where
  initLen : Nat
  respLen : Nat
  ssMLKEM : Option Nat
  ssX25519 : Option Nat
  transcript : Transcript
deriving DecidableEq, Repr

structure AuthFrame where
  wireLen : Nat
  plainLen : Nat
  scheme : Nat
  pubKey : Nat
  pubValid : Bool
  sigValid : Bool
  context : String
deriving DecidableEq, Repr

structure SessionKeys where
  outKey : Nat
  inKey : Nat
deriving DecidableEq, Repr

structure Session where
  keys : SessionKeys
  remoteID : Nat
  remoteScheme : Nat
  remotePubKey : Nat
deriving DecidableEq, Repr

/-- Length-prefixed domain encoding matching sha3Tagged and keccakTagged:
    one length byte followed by the ASCII tag bytes and the payload bytes. -/
def taggedInput (tag : String) (payload : List Nat) : List Nat :=
  tag.length :: (tag.toList.map Char.toNat ++ payload)

def deriveDirKeys
    (hTranscript : Transcript → Nat)
    (hKex : String → Nat → Nat → Nat → Nat)
    (xof : Nat → Direction → Nat)
    (ssMLKEM ssX25519 : Nat)
    (tr : Transcript) : Nat × Nat :=
  let th := hTranscript tr
  let master := hKex keyExchangeTag ssMLKEM ssX25519 th
  (xof master .initToResp, xof master .respToInit)

def roleKeys (role : Role) (pair : Nat × Nat) : SessionKeys :=
  match role with
  | .initiator => ⟨pair.1, pair.2⟩
  | .responder => ⟨pair.2, pair.1⟩

def checkAuth
    (hNodeID : String → Nat → Nat → Nat)
    (dialDest : Option Nat)
    (auth : AuthFrame) : Option (Nat × Nat × Nat) :=
  if auth.wireLen != authMsgSize + tagSize then none
  else if auth.plainLen != authMsgSize then none
  else if auth.scheme != schemeMLDSA44 then none
  else if auth.context != handshakeContext then none
  else
    let id := hNodeID nodeIDTag auth.scheme auth.pubKey
    let destOk := match dialDest with
      | some want => id == want
      | none => true
    if !destOk then none
    else if !(auth.pubValid && auth.sigValid) then none
    else some (id, auth.scheme, auth.pubKey)

def establish
    (hTranscript : Transcript → Nat)
    (hKex : String → Nat → Nat → Nat → Nat)
    (xof : Nat → Direction → Nat)
    (hNodeID : String → Nat → Nat → Nat)
    (role : Role)
    (dialDest : Option Nat)
    (kex : KeyExchange)
    (auth : AuthFrame) : Option Session :=
  if kex.initLen != initMsgSize || kex.respLen != respMsgSize then none
  else if kex.transcript.tag != transcriptTag then none
  else
    match kex.ssMLKEM, kex.ssX25519 with
    | some ssK, some ssX =>
      match checkAuth hNodeID dialDest auth with
      | some (id, scheme, pk) =>
        let keys := roleKeys role (deriveDirKeys hTranscript hKex xof ssK ssX kex.transcript)
        some ⟨keys, id, scheme, pk⟩
      | none => none
    | _, _ => none

-- Connection lifecycle state machine (Handshake runs once; no data before handshake; sticky errors).
structure ConnState where
  hsRun : Bool
  established : Bool
  failed : Bool
deriving DecidableEq, Repr

def initConn : ConnState := ⟨false, false, false⟩

def runHandshake (st : ConnState) (ok : Bool) : ConnState × Bool :=
  if st.hsRun then (st, false)
  else if ok then (⟨true, true, false⟩, true)
  else (⟨true, false, true⟩, false)

def canTransfer (st : ConnState) : Bool :=
  st.established && !st.failed

def failConn (st : ConnState) : ConnState :=
  { st with failed := true }

-- Record framing and nonce/rekey state machine (p2p/qsconn/conn.go).
def u32Max : Nat := 2^32 - 1

def effectiveMaxMessage (cfgMax : Nat) : Nat :=
  let m := if cfgMax == 0 then defaultMaxMessageSize else cfgMax
  min m (u32Max - codeSize - tagSize)

def effectiveReadLimit (cfgMax maxData : Nat) : Nat :=
  let lim := effectiveMaxMessage cfgMax
  if maxData > 0 && maxData < lim then maxData else lim

def acceptRecordLen (minSize maxSize size : Nat) : Bool :=
  decide (minSize ≤ size ∧ size ≤ maxSize)

def acceptWrite (cfgMax dataLen : Nat) : Bool :=
  decide (dataLen ≤ effectiveMaxMessage cfgMax)

def wireFrameBodyLen (dataLen : Nat) : Nat :=
  codeSize + dataLen + tagSize

structure CipherState where
  epoch : Nat
  counter : Nat
deriving DecidableEq, Repr

def advance (s : CipherState) : CipherState :=
  if s.counter + 1 ≥ rekeyInterval then ⟨s.epoch + 1, 0⟩
  else ⟨s.epoch, s.counter + 1⟩

def advanceN : Nat → CipherState → CipherState
  | 0, s => s
  | n + 1, s => advanceN n (advance s)

-- Protocol sizing and domain separation theorems.

theorem handshakeSizes :
    initMsgSize = x25519KeySize + mlkemEncapsulationKeySize ∧
    respMsgSize = x25519KeySize + mlkemCiphertextSize ∧
    authMsgSize = 2 + publicKeySize + signatureSize := by
  decide

theorem distinctProtocolDomains :
    transcriptTag ≠ keyExchangeTag ∧
    handshakeContext ≠ recordContext ∧
    nodeIDTag ≠ recordTag ∧
    transcriptTag ≠ nodeIDTag ∧
    keyExchangeTag ≠ nodeIDTag := by
  decide

theorem allTagsFitSingleByte :
    transcriptTag.length < 256 ∧
    keyExchangeTag.length < 256 ∧
    handshakeContext.length < 256 ∧
    nodeIDTag.length < 256 ∧
    recordTag.length < 256 ∧
    recordContext.length < 256 := by
  decide

private theorem char_toNat_inj {x y : Char} (h : x.toNat = y.toNat) : x = y := by
  have h1 := Char.ofNat_toNat x
  have h2 := Char.ofNat_toNat y
  rw [← h1, ← h2, h]

private theorem map_char_toNat_inj {a b : List Char}
    (h : a.map Char.toNat = b.map Char.toNat) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp at h
      rw [char_toNat_inj h.1, ih h.2]

theorem taggedInputInjective {t₁ t₂ : String} {p₁ p₂ : List Nat}
    (h : taggedInput t₁ p₁ = taggedInput t₂ p₂) : t₁ = t₂ ∧ p₁ = p₂ := by
  unfold taggedInput at h
  injection h with hlen hrest
  have hmlen : (t₁.toList.map Char.toNat).length = (t₂.toList.map Char.toNat).length := by
    simp [String.length] at hlen ⊢
    exact hlen
  have ⟨htag, hpay⟩ := List.append_inj hrest hmlen
  have hchars : t₁.toList = t₂.toList := map_char_toNat_inj htag
  exact ⟨String.ext hchars, hpay⟩

-- Hybrid key exchange and post-quantum identity authentication theorems.

theorem noClassicalDowngrade
    (hTranscript : Transcript → Nat)
    (hKex : String → Nat → Nat → Nat → Nat)
    (xof : Nat → Direction → Nat)
    (hNodeID : String → Nat → Nat → Nat)
    (role : Role) (dialDest : Option Nat) (kex : KeyExchange) (auth : AuthFrame)
    (hNoPQ : kex.ssMLKEM = none) :
    establish hTranscript hKex xof hNodeID role dialDest kex auth = none := by
  unfold establish
  rw [hNoPQ]
  split
  · rfl
  · split <;> rfl

theorem noPQOnlyDowngrade
    (hTranscript : Transcript → Nat)
    (hKex : String → Nat → Nat → Nat → Nat)
    (xof : Nat → Direction → Nat)
    (hNodeID : String → Nat → Nat → Nat)
    (role : Role) (dialDest : Option Nat) (kex : KeyExchange) (auth : AuthFrame)
    (hNoX : kex.ssX25519 = none) :
    establish hTranscript hKex xof hNodeID role dialDest kex auth = none := by
  unfold establish
  rw [hNoX]
  split
  · rfl
  · split
    · rfl
    · cases kex.ssMLKEM <;> rfl

theorem noUnauthenticatedSession
    (hTranscript : Transcript → Nat)
    (hKex : String → Nat → Nat → Nat → Nat)
    (xof : Nat → Direction → Nat)
    (hNodeID : String → Nat → Nat → Nat)
    (role : Role) (dialDest : Option Nat) (kex : KeyExchange) (auth : AuthFrame)
    (hBad : auth.sigValid = false ∨ auth.pubValid = false ∨
            auth.scheme ≠ schemeMLDSA44 ∨ auth.context ≠ handshakeContext) :
    establish hTranscript hKex xof hNodeID role dialDest kex auth = none := by
  have hAuthNone : checkAuth hNodeID dialDest auth = none := by
    unfold checkAuth
    rcases hBad with hs | hp | hsch | hctx
    · simp [hs]
    · simp [hp]
    · simp [hsch]
    · simp [hctx]
  unfold establish
  split
  · rfl
  · split
    · rfl
    · cases kex.ssMLKEM with
      | none => rfl
      | some _ =>
        cases kex.ssX25519 with
        | none => rfl
        | some _ => simp [hAuthNone]

theorem wrongDialDestRefused
    (hTranscript : Transcript → Nat)
    (hKex : String → Nat → Nat → Nat → Nat)
    (xof : Nat → Direction → Nat)
    (hNodeID : String → Nat → Nat → Nat)
    (role : Role) (want : Nat) (kex : KeyExchange) (auth : AuthFrame)
    (hMismatch : hNodeID nodeIDTag auth.scheme auth.pubKey ≠ want) :
    establish hTranscript hKex xof hNodeID role (some want) kex auth = none := by
  have hAuthNone : checkAuth hNodeID (some want) auth = none := by
    unfold checkAuth
    simp [hMismatch]
  unfold establish
  split
  · rfl
  · split
    · rfl
    · cases kex.ssMLKEM with
      | none => rfl
      | some _ =>
        cases kex.ssX25519 with
        | none => rfl
        | some _ => simp [hAuthNone]

theorem requiresHybridAndPQAuth
    {hTranscript : Transcript → Nat}
    {hKex : String → Nat → Nat → Nat → Nat}
    {xof : Nat → Direction → Nat}
    {hNodeID : String → Nat → Nat → Nat}
    {role : Role} {dialDest : Option Nat} {kex : KeyExchange} {auth : AuthFrame} {s : Session}
    (hEst : establish hTranscript hKex xof hNodeID role dialDest kex auth = some s) :
    (∃ ssK ssX, kex.ssMLKEM = some ssK ∧ kex.ssX25519 = some ssX) ∧
    kex.initLen = initMsgSize ∧
    kex.respLen = respMsgSize ∧
    kex.transcript.tag = transcriptTag ∧
    auth.wireLen = authMsgSize + tagSize ∧
    auth.plainLen = authMsgSize ∧
    auth.scheme = schemeMLDSA44 ∧
    auth.context = handshakeContext ∧
    auth.pubValid = true ∧
    auth.sigValid = true ∧
    s.remoteScheme = schemeMLDSA44 ∧
    (∀ want, dialDest = some want → s.remoteID = want) := by
  unfold establish at hEst
  split at hEst
  · contradiction
  rename_i hLens
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hLens
  split at hEst
  · contradiction
  rename_i hTag
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hTag
  cases hK : kex.ssMLKEM with
  | none => rw [hK] at hEst; contradiction
  | some ssK =>
    cases hX : kex.ssX25519 with
    | none => rw [hK, hX] at hEst; contradiction
    | some ssX =>
      rw [hK, hX] at hEst
      cases hCA : checkAuth hNodeID dialDest auth with
      | none => rw [hCA] at hEst; contradiction
      | some res =>
        rcases res with ⟨id, sch, pk⟩
        rw [hCA] at hEst
        injection hEst with hS
        unfold checkAuth at hCA
        split at hCA; · contradiction
        rename_i hW
        split at hCA; · contradiction
        rename_i hP
        split at hCA; · contradiction
        rename_i hSch
        split at hCA; · contradiction
        rename_i hCtx
        dsimp only at hCA
        have hDest : ∀ want, dialDest = some want → hNodeID nodeIDTag auth.scheme auth.pubKey = want := by
          intro want hWant
          rw [hWant] at hCA
          dsimp only at hCA
          split at hCA; · contradiction
          rename_i hOk
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Decidable.not_not] at hOk
          exact hOk
        have hPS : auth.pubValid = true ∧ auth.sigValid = true ∧
            id = hNodeID nodeIDTag auth.scheme auth.pubKey ∧ sch = auth.scheme := by
          cases dialDest with
          | none =>
            dsimp only at hCA
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCA
            split at hCA; · contradiction
            rename_i hOk
            injection hCA with hTuple
            injection hTuple with hId hTuple2
            injection hTuple2 with hSchEq _
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hOk
            exact ⟨hOk.1, hOk.2, hId.symm, hSchEq.symm⟩
          | some w =>
            dsimp only at hCA
            split at hCA; · contradiction
            split at hCA; · contradiction
            rename_i _ hOk
            injection hCA with hTuple
            injection hTuple with hId hTuple2
            injection hTuple2 with hSchEq _
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hOk
            exact ⟨hOk.1, hOk.2, hId.symm, hSchEq.symm⟩
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hW hP hSch hCtx
        refine ⟨⟨ssK, ssX, rfl, rfl⟩, hLens.1, hLens.2, hTag, hW, hP, hSch, hCtx, hPS.1, hPS.2.1, ?_, ?_⟩
        · rw [← hS]; exact hPS.2.2.2.trans hSch
        · intro want hWant
          rw [← hS, hPS.2.2.1]
          exact hDest want hWant

theorem disjointDirectionalKeys
    {hTranscript : Transcript → Nat}
    {hKex : String → Nat → Nat → Nat → Nat}
    {xof : Nat → Direction → Nat}
    (hXofInj : ∀ k₁ d₁ k₂ d₂, xof k₁ d₁ = xof k₂ d₂ → k₁ = k₂ ∧ d₁ = d₂)
    (ssK ssX : Nat) (tr : Transcript) :
    (deriveDirKeys hTranscript hKex xof ssK ssX tr).1 ≠
    (deriveDirKeys hTranscript hKex xof ssK ssX tr).2 := by
  intro hEq
  unfold deriveDirKeys at hEq
  have hDir := (hXofInj _ _ _ _ hEq).2
  contradiction

theorem crossedRoleKeysMatch
    (hTranscript : Transcript → Nat)
    (hKex : String → Nat → Nat → Nat → Nat)
    (xof : Nat → Direction → Nat)
    (ssK ssX : Nat) (tr : Transcript) :
    let pair := deriveDirKeys hTranscript hKex xof ssK ssX tr
    (roleKeys .initiator pair).outKey = (roleKeys .responder pair).inKey ∧
    (roleKeys .initiator pair).inKey = (roleKeys .responder pair).outKey := by
  exact ⟨rfl, rfl⟩

theorem hybridKeySensitivity
    {hTranscript : Transcript → Nat}
    {hKex : String → Nat → Nat → Nat → Nat}
    {xof : Nat → Direction → Nat}
    (hTrInj : ∀ t₁ t₂, hTranscript t₁ = hTranscript t₂ → t₁ = t₂)
    (hKexInj : ∀ tag₁ k₁ x₁ th₁ tag₂ k₂ x₂ th₂,
      hKex tag₁ k₁ x₁ th₁ = hKex tag₂ k₂ x₂ th₂ →
      tag₁ = tag₂ ∧ k₁ = k₂ ∧ x₁ = x₂ ∧ th₁ = th₂)
    (hXofInj : ∀ k₁ d₁ k₂ d₂, xof k₁ d₁ = xof k₂ d₂ → k₁ = k₂ ∧ d₁ = d₂)
    {ssK₁ ssX₁ ssK₂ ssX₂ : Nat} {tr₁ tr₂ : Transcript}
    (hDiff : ssK₁ ≠ ssK₂ ∨ ssX₁ ≠ ssX₂ ∨ tr₁ ≠ tr₂) :
    (deriveDirKeys hTranscript hKex xof ssK₁ ssX₁ tr₁).1 ≠
      (deriveDirKeys hTranscript hKex xof ssK₂ ssX₂ tr₂).1 ∧
    (deriveDirKeys hTranscript hKex xof ssK₁ ssX₁ tr₁).2 ≠
      (deriveDirKeys hTranscript hKex xof ssK₂ ssX₂ tr₂).2 := by
  have hNotMaster :
      hKex keyExchangeTag ssK₁ ssX₁ (hTranscript tr₁) ≠
      hKex keyExchangeTag ssK₂ ssX₂ (hTranscript tr₂) := by
    intro hM
    obtain ⟨_, hK, hX, hTh⟩ := hKexInj _ _ _ _ _ _ _ _ hM
    have hTr := hTrInj _ _ hTh
    rcases hDiff with hk | hx | ht
    · exact hk hK
    · exact hx hX
    · exact ht hTr
  constructor
  · intro h1
    exact hNotMaster (hXofInj _ _ _ _ h1).1
  · intro h2
    exact hNotMaster (hXofInj _ _ _ _ h2).1

-- Connection lifecycle theorems.

theorem handshakeOnce (st : ConnState) (ok : Bool) (hRan : st.hsRun = true) :
    runHandshake st ok = (st, false) := by
  simp [runHandshake, hRan]

theorem noTransferBeforeHandshake :
    canTransfer initConn = false := by
  rfl

theorem failedHandshakeBlocksTransfer (st : ConnState) (hFresh : st.hsRun = false) :
    canTransfer (runHandshake st false).1 = false := by
  simp [runHandshake, hFresh, canTransfer]

theorem failureClosesConn (st : ConnState) :
    canTransfer (failConn st) = false := by
  simp [failConn, canTransfer]

-- Record framing and nonce wraparound theorems.

theorem readLimitNoOverflow (cfgMax maxData : Nat) :
    codeSize + effectiveReadLimit cfgMax maxData + tagSize ≤ u32Max := by
  have hMax : effectiveMaxMessage cfgMax ≤ u32Max - codeSize - tagSize := by
    unfold effectiveMaxMessage
    exact Nat.min_le_right _ _
  have hLim : effectiveReadLimit cfgMax maxData ≤ effectiveMaxMessage cfgMax := by
    unfold effectiveReadLimit
    dsimp only
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      omega
    · exact Nat.le_refl _
  have hCap : codeSize + tagSize ≤ u32Max := by decide
  omega

theorem recordRejectsTruncatedAndOversized (cfgMax maxData size : Nat)
    (hBad : size < codeSize + tagSize ∨
            size > codeSize + effectiveReadLimit cfgMax maxData + tagSize) :
    acceptRecordLen (codeSize + tagSize)
      (codeSize + effectiveReadLimit cfgMax maxData + tagSize) size = false := by
  unfold acceptRecordLen
  simp only [decide_eq_false_iff_not, not_and]
  omega

theorem writeAcceptedMatchesReader (cfgMax dataLen : Nat)
    (hOk : acceptWrite cfgMax dataLen = true) :
    acceptRecordLen (codeSize + tagSize)
      (codeSize + effectiveMaxMessage cfgMax + tagSize)
      (wireFrameBodyLen dataLen) = true := by
  unfold acceptWrite at hOk
  unfold acceptRecordLen wireFrameBodyLen
  simp only [decide_eq_true_eq] at hOk ⊢
  omega

theorem advanceCounterBound (s : CipherState) :
    (advance s).counter < rekeyInterval := by
  unfold advance
  split
  · dsimp only; decide
  · dsimp only; omega

theorem advanceNExact (n e c : Nat) (hc : c < rekeyInterval) :
    advanceN n ⟨e, c⟩ = ⟨e + (c + n) / rekeyInterval, (c + n) % rekeyInterval⟩ := by
  induction n generalizing e c with
  | zero =>
    simp [advanceN, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]
  | succ k ih =>
    unfold advanceN advance
    dsimp only
    split
    · rename_i hge
      have hEq : c + 1 = rekeyInterval := by omega
      have hPos : 0 < rekeyInterval := by decide
      rw [ih (e + 1) 0 hPos]
      have hSum : c + (k + 1) = rekeyInterval + k := by omega
      rw [hSum, Nat.add_div_left k hPos, Nat.add_mod_left]
      simp only [Nat.zero_add, CipherState.mk.injEq, and_true]
      omega
    · rename_i hlt
      have hLt' : c + 1 < rekeyInterval := by omega
      rw [ih e (c + 1) hLt']
      have hSum : c + 1 + k = c + (k + 1) := by omega
      rw [hSum]

theorem nonceNeverWraps (n : Nat) :
    (advanceN n ⟨0, 0⟩).counter < rekeyInterval ∧
    (advanceN n ⟨0, 0⟩).counter < 2^64 := by
  have hPos : 0 < rekeyInterval := by decide
  rw [advanceNExact n 0 0 hPos]
  have hMod : (0 + n) % rekeyInterval < rekeyInterval := Nat.mod_lt _ hPos
  have hCap : rekeyInterval < 2^64 := by decide
  exact ⟨hMod, Nat.lt_trans hMod hCap⟩

theorem uniqueKeyNoncePair {i j : Nat} (hNe : i ≠ j) :
    advanceN i ⟨0, 0⟩ ≠ advanceN j ⟨0, 0⟩ := by
  intro hEq
  have hPos : 0 < rekeyInterval := by decide
  rw [advanceNExact i 0 0 hPos, advanceNExact j 0 0 hPos] at hEq
  simp only [Nat.zero_add, CipherState.mk.injEq] at hEq
  obtain ⟨hDiv, hMod⟩ := hEq
  have hi := Nat.div_add_mod i rekeyInterval
  have hj := Nat.div_add_mod j rekeyInterval
  rw [hDiv, hMod] at hi
  exact hNe (hi.symm.trans hj)

end Ghost.P2P.Handshake

#print axioms Ghost.P2P.Handshake.handshakeSizes
#print axioms Ghost.P2P.Handshake.distinctProtocolDomains
#print axioms Ghost.P2P.Handshake.allTagsFitSingleByte
#print axioms Ghost.P2P.Handshake.taggedInputInjective
#print axioms Ghost.P2P.Handshake.noClassicalDowngrade
#print axioms Ghost.P2P.Handshake.noPQOnlyDowngrade
#print axioms Ghost.P2P.Handshake.noUnauthenticatedSession
#print axioms Ghost.P2P.Handshake.wrongDialDestRefused
#print axioms Ghost.P2P.Handshake.requiresHybridAndPQAuth
#print axioms Ghost.P2P.Handshake.disjointDirectionalKeys
#print axioms Ghost.P2P.Handshake.crossedRoleKeysMatch
#print axioms Ghost.P2P.Handshake.hybridKeySensitivity
#print axioms Ghost.P2P.Handshake.handshakeOnce
#print axioms Ghost.P2P.Handshake.noTransferBeforeHandshake
#print axioms Ghost.P2P.Handshake.failedHandshakeBlocksTransfer
#print axioms Ghost.P2P.Handshake.failureClosesConn
#print axioms Ghost.P2P.Handshake.readLimitNoOverflow
#print axioms Ghost.P2P.Handshake.recordRejectsTruncatedAndOversized
#print axioms Ghost.P2P.Handshake.writeAcceptedMatchesReader
#print axioms Ghost.P2P.Handshake.advanceCounterBound
#print axioms Ghost.P2P.Handshake.advanceNExact
#print axioms Ghost.P2P.Handshake.nonceNeverWraps
#print axioms Ghost.P2P.Handshake.uniqueKeyNoncePair
