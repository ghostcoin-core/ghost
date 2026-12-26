import ConfirmedAction

namespace Ghost.Confirmation

-- A full header chain can hold headers on several branches. Its best
-- vector is indexed from the trusted start, which can be above genesis.
structure FullView where
  start : Nat
  best : List Nat
  held : Nat → Option Header

def bestAt (c : FullView) (h : Nat) :=
  if h < c.start then none else c.best[h-c.start]?

structure Action where
  chain : Nat
  genesis : Nat
  digest : Nat
  commitment : Nat
  deriving DecidableEq

def localCheck (o : Operations) (a : Action) (p : Pair) : Verdict Append :=
  if p.tx.kind = accountType then
    need (o.verifyEnvelope p.tx a.chain a.genesis) .transaction fun signed =>
    pass (decide (signed.tx.destination = .coin)) .effect (commit o p signed.tx)
  else if p.tx.kind = coinType then
    thenCheck (coinReveal o.logs p) fun item =>
    pass ((o.logs.fields p.tx).chain == a.chain) .network (.ok item)
  else .failed .effect

def coinAction (o : Operations) (a : Action) (c : FullView) (h block : Nat) (b : Body) :=
  pass (h != 0 && decide (bestAt c h = some block)) .block <|
  pass ((bestAt c 0).all (· == a.genesis)) .network <|
  need (c.held block) .block fun header =>
  thenCheck (checkPair o.codec header a.digest b) fun p =>
  thenCheck (localCheck o a p) fun item =>
  pass (item.leaf == a.commitment) .effect (.ok item)

def localAgrees (o : Operations) (a : Action) (p : Pair) (item : Append) :=
  (p.tx.kind = accountType ∧ ∃ signed, o.verifyEnvelope p.tx a.chain a.genesis = some signed ∧
    signed.tx.destination = .coin ∧ commitAgrees o p signed.tx item) ∨
  (p.tx.kind = coinType ∧ coinAgrees o.logs p item ∧ (o.logs.fields p.tx).chain = a.chain)

theorem localIff (o : Operations) (a : Action) (p : Pair) (item : Append) :
    localCheck o a p = .ok item ↔ localAgrees o a p item := by
  by_cases acc : p.tx.kind = accountType
  · simp [localCheck,localAgrees,acc,accountType,coinType,needIff,passIff,commitIff]
  · by_cases coin : p.tx.kind = coinType
    · simp [localCheck,localAgrees,coin,accountType,coinType,thenIff,passIff,coinIff]
    · simp [localCheck,localAgrees,acc,coin]

theorem coinActionIff (o : Operations) (a : Action) (c : FullView)
    (h block : Nat) (b : Body) (item : Append) :
    coinAction o a c h block b = .ok item ↔ h ≠ 0 ∧ bestAt c h = some block ∧
      (∀ genesis, bestAt c 0 = some genesis → genesis = a.genesis) ∧
      ∃ header p, c.held block = some header ∧ certified o.codec header a.digest b p ∧
        localAgrees o a p item ∧ item.leaf = a.commitment := by
  simp only [coinAction,passIff,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,
    Option.all_eq_true,needIff,thenIff,pairIff,localIff,Verdict.ok.injEq]
  constructor
  · rintro ⟨⟨nz,best⟩,domain,header,held,p,certifiedHere,_,approved,leaf,rfl⟩
    exact ⟨nz,best,domain,header,p,held,certifiedHere,approved,leaf⟩
  · rintro ⟨nz,best,domain,header,p,held,certifiedHere,approved,leaf⟩
    exact ⟨⟨nz,best⟩,domain,header,held,p,certifiedHere,item,approved,leaf,rfl⟩

theorem noSideHeader (o : Operations) (a : Action) (c : FullView)
    (h block : Nat) (b : Body) (side : bestAt c h ≠ some block) :
    coinAction o a c h block b = .failed .block := by
  simp [coinAction,pass,side]

theorem pinnedAboveGenesis {c : FullView} (later : 0 < c.start) (genesis : Nat) :
    (bestAt c 0).all (· == genesis) = true := by simp [bestAt,later]

theorem fullOnBranch {o : Operations} {a : Action} {c : FullView}
    {h block : Nat} {b : Body} {item : Append} {s : Ghost.Best.Store}
    (ok : coinAction o a c h block b = .ok item)
    (start : c.start = s.start) (linked : Ghost.Best.Linked s c.best) :
    s.number block = h ∧ block ∈ c.best ∧ item.leaf = a.commitment ∧
      ∃ p, b.txs[p.index]? = some p.tx ∧ b.receipts[p.index]? = some p.receipt ∧
        o.codec.digest p.tx = a.digest ∧ localAgrees o a p item := by
  obtain ⟨_,selected,_,header,p,_,certifiedHere,agrees,leaf⟩ := (coinActionIff ..).mp ok
  have active : Ghost.Best.lookup s c.best h = some block := by
    simpa [bestAt,Ghost.Best.lookup,start] using selected
  obtain ⟨number,mem⟩ := (Ghost.Best.indexed linked).mp active
  obtain ⟨tx,r,digest,_⟩ := samePosition ((pairIff ..).mpr certifiedHere)
  exact ⟨number,mem,leaf,p,tx,r,digest,agrees⟩

theorem lostFullConfirmation {o : Operations} {a : Action} {c : FullView}
    {h block : Nat} {b : Body} {s : Ghost.Best.Store} {old : Ghost.Best.Path} {idx : Nat}
    (start : c.start = s.start) (left : Ghost.Best.Linked s old) (right : Ghost.Best.Linked s c.best)
    (loc : old[idx]? = some block) (cut : (Ghost.Best.replacement s old c.best).keep ≤ idx) :
    coinAction o a c h block b = .failed .block := by
  apply noSideHeader
  intro best
  have active : Ghost.Best.lookup s c.best h = some block := by
    simpa [bestAt,Ghost.Best.lookup,start] using best
  exact Ghost.Best.orphaned left right loc cut ((Ghost.Best.indexed right).mp active).2

end Ghost.Confirmation

#print axioms Ghost.Confirmation.localIff
#print axioms Ghost.Confirmation.coinActionIff
#print axioms Ghost.Confirmation.noSideHeader
#print axioms Ghost.Confirmation.pinnedAboveGenesis
#print axioms Ghost.Confirmation.fullOnBranch
#print axioms Ghost.Confirmation.lostFullConfirmation
