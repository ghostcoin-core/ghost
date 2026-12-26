import SelectedHeader
import FundingAgreement

namespace Ghost.Confirmation

structure Pending where
  network : Nat
  digest : Nat
  deriving DecidableEq

def track (o : Codec) (c : View) (approved : Blob) : Pending := ⟨c.network,o.digest approved⟩

def pending (o : Operations) (intent : Pending) (c : View) (h : Nat) (b : Body) : Verdict Inclusion :=
  pass (c.network == intent.network) .network <|
  thenCheck (included o.codec c h intent.digest b) fun pair =>
  thenCheck (checkReveal o.logs pair.2) fun _ => .ok pair.1

def funded (o : Operations) (r : Request) (c : View) (h sent : Nat) (b : Body) :
    Verdict (Inclusion × Append) :=
  pass (r.genesis == c.genesis) .network <|
  thenCheck (included o.codec c h sent b) fun pair =>
  thenCheck (fundingCheck o r pair.2) fun verified =>
  pass (verified == sent) .transaction <|
  thenCheck (commit o pair.2 r.tx) fun item => .ok (pair.1,item)

theorem pendingIff (o : Operations) (intent : Pending) (c : View) (h : Nat) (b : Body) (i : Inclusion) :
    pending o intent c h b = .ok i ↔ c.network = intent.network ∧
    ∃ p, includedAt o.codec c h intent.digest b i p ∧
      ((∃ a, coinAgrees o.logs p a) ∨ dataAgrees o.logs p) := by
  simp only [pending,passIff,beq_iff_eq,thenIff,Verdict.ok.injEq]
  constructor
  · rintro ⟨network,⟨inc,p⟩,atPair,⟨⟩,ok,rfl⟩
    exact ⟨network,p,(includedIff ..).mp atPair,(revealIff ..).mp ok⟩
  · rintro ⟨network,p,atPair,ok⟩
    exact ⟨network,(i,p),(includedIff ..).mpr atPair,(),(revealIff ..).mpr ok,rfl⟩

theorem fundedIff (o : Operations) (r : Request) (c : View) (h sent : Nat) (b : Body)
    (i : Inclusion) (a : Append) :
    funded o r c h sent b = .ok (i,a) ↔ r.genesis = c.genesis ∧
      ∃ p, includedAt o.codec c h sent b i p ∧ p.tx.size ≤ maxEnvelope ∧
        o.verifyEnvelope p.tx r.tx.chain r.genesis = some ⟨r.tx,r.sender,r.scheme,sent⟩ ∧
        commitAgrees o p r.tx a := by
  simp only [funded,passIff,beq_iff_eq,thenIff,Verdict.ok.injEq,Prod.mk.injEq,fundingIff,commitIff]
  constructor
  · rintro ⟨network,⟨inc,p⟩,atPair,_,⟨size,verified⟩,rfl,_,ok,rfl,rfl⟩
    exact ⟨network,p,(includedIff ..).mp atPair,size,verified,ok⟩
  · rintro ⟨network,p,atPair,size,verified,ok⟩
    exact ⟨network,(i,p),(includedIff ..).mpr atPair,sent,⟨size,verified⟩,rfl,a,ok,rfl,rfl⟩

theorem trackedPayment {o : Operations} {approved : Blob} {atSend c : View}
    {h : Nat} {b : Body} {i : Inclusion}
    (ok : pending o (track o.codec atSend approved) c h b = .ok i)
    (binding : ∀ tx ∈ b.txs, o.codec.digest tx = o.codec.digest approved → tx = approved) :
    c.network = atSend.network ∧ b.txs[i.index]? = some approved ∧
      ∃ receipt, b.receipts[i.index]? = some receipt ∧
        ((∃ a, coinAgrees o.logs ⟨i.index,approved,receipt⟩ a) ∨
          dataAgrees o.logs ⟨i.index,approved,receipt⟩) := by
  obtain ⟨network,p,inner,effectOK⟩ := (pendingIff ..).mp ok
  obtain ⟨_,_,_,_,idx,tx,receipt,digest,_⟩ := inclusionEvidence inner
  have eq := binding p.tx (List.mem_of_getElem? tx) digest
  rw [eq] at tx
  refine ⟨network,tx,p.receipt,receipt,?_⟩
  rw [idx,← eq]
  exact effectOK

theorem settledPayment {o : Operations} {intent : Pending} {c now : View}
    {h : Nat} {b : Body} {i : Inclusion}
    (ok : pending o intent c h b = .ok i) (deep : settledAt i now = .ok true) :
    now.network = intent.network ∧ hashAt c h = some i.block ∧
      hashAt now h = some i.block ∧ (headerAt now h).isSome = true ∧ h+2 ≤ now.tip ∧
      ∃ p, i.index = p.index ∧ b.txs[i.index]? = some p.tx ∧
        b.receipts[i.index]? = some p.receipt ∧ o.codec.digest p.tx = intent.digest ∧
        ((∃ a, coinAgrees o.logs p a) ∨ dataAgrees o.logs p) := by
  obtain ⟨network,p,inner,effectOK⟩ := (pendingIff ..).mp ok
  obtain ⟨old,atHeight,_,block,idx,tx,r,digest,_⟩ := inclusionEvidence inner
  obtain ⟨new,held,still,depth⟩ := (settledIff ..).mp deep
  rw [atHeight] at held still depth
  exact ⟨new.symm.trans (old.trans network),block,still,held,depth,p,idx,tx,r,digest,effectOK⟩

theorem settledCommit {o : Operations} {r : Request} {c now : View}
    {h sent : Nat} {b : Body} {i : Inclusion} {a : Append}
    (ok : funded o r c h sent b = .ok (i,a)) (deep : settledAt i now = .ok true) :
    hashAt c h = some i.block ∧ hashAt now h = some i.block ∧ h+2 ≤ now.tip ∧
      ∃ p, b.txs[i.index]? = some p.tx ∧ b.receipts[i.index]? = some p.receipt ∧
        o.verifyEnvelope p.tx r.tx.chain r.genesis = some ⟨r.tx,r.sender,r.scheme,sent⟩ ∧
        commitAgrees o p r.tx a := by
  obtain ⟨_,p,inner,_,approved,log⟩ := (fundedIff ..).mp ok
  obtain ⟨_,atHeight,_,block,_,tx,receipt,_,_⟩ := inclusionEvidence inner
  obtain ⟨_,_,still,depth⟩ := (settledIff ..).mp deep
  rw [atHeight] at still depth
  exact ⟨block,still,depth,p,tx,receipt,approved,log⟩

theorem uniqueConfirmation {o : Operations} {intent : Pending} {c : View} {h : Nat}
    {left right : Body} {i j : Inclusion}
    (first : pending o intent c h left = .ok i)
    (second : pending o intent c h right = .ok j)
    (txBinding : o.codec.root left.txs = o.codec.root right.txs → left.txs = right.txs)
    (receiptBinding : o.codec.root left.receipts = o.codec.root right.receipts →
       left.receipts = right.receipts) :
    i = j ∧ ∃ receipt, left.receipts[i.index]? = some receipt ∧
      right.receipts[j.index]? = some receipt := by
  obtain ⟨_,p,⟨_,a,x,header,hash,valid,rfl⟩,_⟩ := (pendingIff ..).mp first
  obtain ⟨_,q,⟨_,b,y,header',hash',valid',rfl⟩,_⟩ := (pendingIff ..).mp second
  have headers := Option.some.inj (header.symm.trans header')
  have blocks := Option.some.inj (hash.symm.trans hash')
  subst b y
  have pair := sameRoots ((pairIff ..).mpr valid) ((pairIff ..).mpr valid') txBinding receiptBinding
  subst q
  exact ⟨rfl,p.receipt,valid.2.2.2.2.2.2.2.2,valid'.2.2.2.2.2.2.2.2⟩

end Ghost.Confirmation

#print axioms Ghost.Confirmation.pendingIff
#print axioms Ghost.Confirmation.fundedIff
#print axioms Ghost.Confirmation.trackedPayment
#print axioms Ghost.Confirmation.settledPayment
#print axioms Ghost.Confirmation.settledCommit
#print axioms Ghost.Confirmation.uniqueConfirmation
