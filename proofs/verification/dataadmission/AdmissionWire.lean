import AdmissionRules

namespace Ghost.DataAdmission
open RevealEncoding

def Widths (s : Snapshot) (t : Terms) :=
  s.chainId.length = 8 ∧ s.root.length = 32 ∧ s.marker.length = 32 ∧
  s.fingerprint.length = 32 ∧ t.party.length = 20

-- Expected public output of the opaque prover, coupled to a possibly
-- newer checked record for submission. The caller must separately supply
-- that the observed statement equals these public fields.
def handoff (made fresh : Snapshot) (t : Terms) : Data :=
  let r := request made t
  let p := parameters made
  { now := fresh.now
    network := made.now.tip.network
    recordTip := fresh.recordTip
    version := p.version
    chain := p.chainId
    recordChain := fresh.chainId
    marker := made.marker
    recordMarker := fresh.marker
    root := r.root
    fee := r.fee
    spent := fresh.spent
    recordRoot := fresh.root
    cf := made.fingerprint
    recordCF := fresh.fingerprint
    purpose := r.purpose
    party := r.party }

def SameRecord (made fresh : Snapshot) :=
  made.now.tip.network = fresh.now.tip.network ∧ made.chainId = fresh.chainId ∧
  made.root = fresh.root ∧ made.marker = fresh.marker ∧ made.fingerprint = fresh.fingerprint

theorem requestWords (s : Snapshot) (t : Terms) :
    (request s t).purpose = t.purpose ∧ (request s t).root = s.root ∧
    (request s t).party.take 12 = List.replicate 12 0 ∧
    (request s t).party.drop 12 = t.party ∧
    (request s t).fee = List.replicate 16 0 ++ t.fee.val ∧
    (request s t).rule = List.replicate 32 0 := by
  simp [request,feeWord]

theorem feeBytes (a : Amount) :
    (feeWord a).length = 32 ∧ (feeWord a).drop 16 = a.val ∧
      HeaderParse.integer (feeWord a) = HeaderParse.integer a.val ∧
      HeaderParse.integer a.val < 2^128 := by
  have bound := HeaderParse.integer_width (Nat.le_of_eq a.property)
  exact ⟨by simp [feeWord,a.property],by simp [feeWord],HeaderParse.zero_padded 16 a.val,bound⟩

theorem feeUnique {a b : Amount} : feeWord a = feeWord b ↔ a = b := by
  constructor
  · intro same
    apply Subtype.ext
    rw [← (feeBytes a).2.1, ← (feeBytes b).2.1,same]
  · exact congrArg feeWord

theorem packetWidths {made : Snapshot} {t : Terms} (fresh : Snapshot) (w : Widths made t) :
    (handoff made fresh t).Widths := by
  obtain ⟨chain,root,marker,fp,party⟩ := w
  simp [handoff,Data.Widths,Common.Widths,parameters,request,chain,root,marker,fp,party,
    (feeBytes t.fee).1]

-- The earlier approval and the encoder call the same native status and
-- fee methods. Check error identity, including stale-before-spent priority.
def sharedError : Fault → Option Error
  | .wrongTip => some .wrongTip
  | .spent => some .spent
  | .fee => some .fee
  | .feeHeader => some .feeHeader
  | .feeRange => some .feeRange
  | .feeWindow => some .feeWindow
  | .feeCover => some .feeCover
  | _ => none

theorem sharedFeeError (q : QuoteFault) :
    sharedError (Data.failure q) = feeError (.error q) := by
  cases q <;> rfl

theorem sharedStatus (made fresh : Snapshot) (t : Terms) :
    ((handoff made fresh t).recover.bind sharedError) = (status fresh).reason := by
  by_cases h : fresh.now.tip = fresh.recordTip <;> cases spent : fresh.spent <;>
    simp [handoff,Data.recover,h,stop,sharedError,status,reject,spent]

theorem sameStatus (made fresh : Snapshot) (t : Terms) :
    (handoff made fresh t).recover = none ↔ Current fresh := by
  rw [dataRecovery]; rfl

theorem approvalIff (made fresh : Snapshot) (t : Terms) (n : Nat) :
    (handoff made fresh t).Authorized n ↔ Current fresh ∧ SameRecord made fresh ∧
      fresh.now.quote .data t.fee.val = .ok t.fee ∧ n ≤ 1638400 := by
  simp [Data.Authorized,Data.Matched,Current,SameRecord,handoff,parameters,request,
    (feeBytes t.fee).2.1,feeUnique,and_assoc]

theorem submissionIff {made fresh : Snapshot} {t : Terms} {observed : Data}
    (bound : observed = handoff made fresh t) (width : Widths made t)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : Pending) :
    observed.tracked digest proof = .ok (bytes,ticket) ↔
      Current fresh ∧ SameRecord made fresh ∧ fresh.now.quote .data t.fee.val = .ok t.fee ∧
      proof.length ≤ 1638400 ∧ bytes = observed.packet proof ∧
      ticket.network = fresh.now.tip.network ∧ ticket.hash = digest bytes := by
  subst observed
  rw [dataTracked _ _ _ _ _ (packetWidths fresh width),approvalIff]
  simp only [and_assoc]
  rfl

theorem singleTip {s : Snapshot} {t : Terms} {observed : Data}
    (bound : observed = handoff s s t) (width : Widths s t)
    (launch : (run (release s t)).reason = none)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : Pending) :
    observed.tracked digest proof = .ok (bytes,ticket) ↔
      s.now.quote .data t.fee.val = .ok t.fee ∧ proof.length ≤ 1638400 ∧
      bytes = observed.packet proof ∧ ticket.network = s.now.tip.network ∧ ticket.hash = digest bytes := by
  rw [submissionIff bound width]
  simp [(releaseIff s t).mp launch,SameRecord]

theorem differentQuote {s : Snapshot} {t : Terms} {observed : Data} {returned : Amount}
    (bound : observed = handoff s s t) (width : Widths s t)
    (now : Current s) (owner : s.owns = true) (fee : InRange t.fee)
    (reply : s.now.quote .data t.fee.val = .ok returned) (other : returned ≠ t.fee) (proof : Bytes) :
    (run (release s t)).reason = none ∧ ∀ bytes, observed.encode proof ≠ .ok bytes := by
  refine ⟨(releaseIff _ _).mpr ⟨now,fee,owner,_,reply⟩,?_⟩
  subst observed
  intro bytes encoded
  have eq := ((approvalIff _ _ _ _).mp ((dataIff _ _ _ (packetWidths _ width)).mp encoded).1).2.2.1
  exact other (Except.ok.inj (reply.symm.trans eq))

theorem packetFields {made fresh : Snapshot} {t : Terms} {observed : Data}
    (bound : observed = handoff made fresh t) (width : Widths made t) (proof : Bytes) :
    splitBytes (widths proof.length ++ [32,124]) (observed.packet proof) =
      [[81],[0,1],made.chainId,made.marker,made.root,Data.action t.purpose,t.party,
       List.replicate 32 0,feeWord t.fee,proof,List.replicate (1638400-proof.length) 0,
       made.fingerprint,List.replicate 124 0] := by
  subst observed
  rw [dataSlices _ _ (packetWidths _ width)]
  simp [handoff,parameters,request]

#print axioms requestWords
#print axioms feeBytes
#print axioms feeUnique
#print axioms packetWidths
#print axioms sharedFeeError
#print axioms sharedStatus
#print axioms sameStatus
#print axioms approvalIff
#print axioms submissionIff
#print axioms singleTip
#print axioms differentQuote
#print axioms packetFields

end Ghost.DataAdmission
