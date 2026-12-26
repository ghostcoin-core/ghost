import PayChoices

namespace Ghost.CoinAdmission

def Checked (s : Snapshot) :=
  s.recordChain < 256^8 ∧ s.coin.leaf < 256^32 ∧ s.coin.marker < 256^32

def WellFormed (r : Reply) :=
  r.remainder.length = 32 ∧ r.note.length = 380 ∧ r.tag.length = 16 ∧ r.nextMarker.length = 32

def mapped : CoinRecovery.Status → RevealEncoding.Status
  | .spent => .spent
  | .empty => .empty
  | .waiting => .waiting
  | .settled a => .settled (pack 32 a.root)

-- Expected public proof fields at construction, paired with the
-- possibly newer coin against which the encoder checks submission.
def handoff (made fresh : Snapshot) (t : Terms) (r : Reply) : RevealEncoding.Coin :=
  let p := request made t
  { now := fresh.now
    network := made.now.tip.network
    recordTip := fresh.recordTip
    version := p.version
    chain := p.chain
    recordChain := pack 8 fresh.recordChain
    marker := pack 32 made.coin.marker
    recordMarker := pack 32 fresh.coin.marker
    root := p.root
    fee := field p.fee
    status := mapped fresh.state
    commitment := pack 32 made.coin.leaf
    recordCommitment := pack 32 fresh.coin.leaf
    tree := made.coin.tree
    recordTree := fresh.coin.tree
    position := made.coin.position
    recordPosition := fresh.coin.position
    height := p.height
    approved := amount made.fee
    remainder := r.remainder
    recipient := p.recipient
    out := field p.payout
    note := r.note
    tag := r.tag }

def Matching (made fresh : Snapshot) (t : Terms) :=
  fresh.now.tip.network = made.now.tip.network ∧ Current fresh t ∧
  made.coin.leaf = fresh.coin.leaf ∧ made.coin.tree = fresh.coin.tree ∧
  made.coin.position = fresh.coin.position ∧ made.coin.marker = fresh.coin.marker

def RootAccepted (made fresh : Snapshot) :=
  (mapped fresh.state).root = pack 32 made.selected.root ∨
  (made.selected.height + 2 ≤ fresh.now.height ∧
    fresh.now.roots made.selected.height = some (pack 32 made.selected.root))

def Quoted (made fresh : Snapshot) :=
  ∃ a, fresh.now.quote .coin (pack 16 made.fee) = .ok a

theorem mappedIff (state : CoinRecovery.Status) :
    (∃ r, mapped state = .settled r) ↔ ∃ a, state = .settled a := by
  cases state <;> simp [mapped]

variable {made fresh : Snapshot} {t : Terms} {r : Reply} {x : RevealEncoding.Coin}

theorem approvedWords (fixed : Checked made) (root : made.selected.root < 256^32)
    (recipient : t.recipient < 256^20) (ok : (run (approval made t)).error = none) :
    (request made t).version = [0,2] ∧ value (request made t).chain = made.recordChain ∧
    (request made t).domain = made.domain ∧ value (request made t).root = made.selected.root ∧
    pack 32 made.coin.marker ≠ List.replicate 32 0 ∧
    (request made t).recipient ≠ List.replicate 20 0 ∧
    value (request made t).recipient = t.recipient := by
  obtain ⟨⟨⟨_,id,_⟩,_,marker,_⟩,_,_,addr,_⟩ := (approvalIff _ _).mp ok
  refine ⟨rfl,?_,rfl,readPacked root,?_,?_,readPacked recipient⟩
  · change value (pack 8 t.chain) = made.recordChain
    rw [id,readPacked fixed.1]
  · exact fun bad => marker ((reservedIff fixed.2.2).mp bad)
  · exact fun bad => addr ((reservedIff recipient).mp bad)

theorem widths (made fresh : Snapshot) (t : Terms) (ok : WellFormed r) :
    (handoff made fresh t r).Widths := by
  obtain ⟨a,b,c,_⟩ := ok
  simp [RevealEncoding.Coin.Widths,RevealEncoding.Common.Widths,handoff,request,field,
    RevealEncoding.feeWord,amount,packedSize,a,b,c]

theorem sameStatus (made : Snapshot) (r : Reply) (id : t.chain < 256^8) (wf : Checked fresh) :
    (handoff made fresh t r).recover.map Error.chain = settled fresh t := by
  have chain := injective id wf.1
  by_cases same : fresh.now.tip = fresh.recordTip
  · by_cases eq : t.chain = fresh.recordChain <;> cases state : fresh.state <;>
      simp [RevealEncoding.Coin.recover,settled,handoff,request,state,mapped,same,chain,eq]
  · simp [RevealEncoding.Coin.recover,settled,handoff,same]

theorem matchingIff (a : Checked made) (b : Checked fresh) (id : t.chain < 256^8) (r : Reply) :
    (handoff made fresh t r).Matched ↔ Matching made fresh t := by
  simp [RevealEncoding.Coin.Matched,Matching,Current,handoff,request,field,
    injective id b.1,injective a.2.1 b.2.1,injective a.2.2 b.2.2,mappedIff,and_assoc]

theorem submissionIff (a : Checked made) (b : Checked fresh) (id : t.chain < 256^8)
    (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : RevealEncoding.Pending) :
    x.tracked digest proof = .ok (bytes,ticket) ↔ Matching made fresh t ∧
      RootAccepted made fresh ∧ Quoted made fresh ∧ proof.length ≤ 1638400 ∧
      bytes = x.packet proof ∧ ticket.network = fresh.now.tip.network ∧ ticket.hash = digest bytes := by
  subst x
  rw [RevealEncoding.coinTracked _ _ _ _ _ (widths _ _ _ wf),RevealEncoding.Coin.Authorized,
    matchingIff a b id]
  simp only [and_assoc]
  rfl

theorem changedRoot (a : Checked made) (b : Checked fresh) (id : t.chain < 256^8)
    (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (changed : (mapped fresh.state).root ≠ pack 32 made.selected.root)
    {digest : Bytes → Bytes} {proof bytes : Bytes} {ticket : RevealEncoding.Pending}
    (ok : x.tracked digest proof = .ok (bytes,ticket)) :
    made.selected.height + 2 ≤ fresh.now.height ∧
      fresh.now.roots made.selected.height = some (pack 32 made.selected.root) :=
  ((submissionIff a b id wf observed _ _ _ _).mp ok).2.1.resolve_left changed

theorem exactFields (wf : WellFormed r) (observed : x = handoff made fresh t r) (proof : Bytes) :
    RevealEncoding.splitBytes (RevealEncoding.widths proof.length ++ [380,16]) (x.packet proof) =
      [[80],[0,2],pack 8 t.chain,pack 32 made.coin.marker,pack 32 made.selected.root,r.remainder,
       pack 20 t.recipient,field (request made t).payout,field made.fee,proof,
       List.replicate (1638400-proof.length) 0,r.note,r.tag] := by
  subst x
  rw [RevealEncoding.coinSlices _ _ (widths _ _ _ wf)]
  rfl

-- Read the actual payout and fee from the submitted bytes, independently
-- of the arithmetic order the prover used for the remainder.
theorem packetBudget (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (bound : made.coin.amount ≤ limit) (recipient : t.recipient < 256^20)
    (approved : (run (approval made t)).error = none)
    {digest : Bytes → Bytes} {proof bytes : Bytes} {ticket : RevealEncoding.Pending}
    (ok : x.tracked digest proof = .ok (bytes,ticket)) :
    let paid := value ((bytes.drop 127).take 32)
    let fee := value ((bytes.drop 159).take 32)
    bytes.length = 1638987 ∧ value ((bytes.drop 107).take 20) = t.recipient ∧
      paid = (request made t).payout ∧ fee = made.fee ∧
      paid + (request made t).change + fee = made.coin.amount ∧
      0 < paid ∧ fee ≤ t.limit ∧ ((request made t).change = 0 ↔ t.partialAmount = none) := by
  have valid : x.Widths := observed.symm ▸ widths made fresh t wf
  obtain ⟨allowed,packet,_⟩ := (RevealEncoding.coinTracked _ _ _ _ _ valid).mp ok
  have size := packet ▸ RevealEncoding.coinLength x proof valid allowed.2.2.2
  have slices := exactFields wf observed proof
  rw [← packet] at slices
  simp only [RevealEncoding.widths,List.cons_append,List.nil_append,RevealEncoding.splitBytes,
    List.drop_drop,List.cons.injEq] at slices
  obtain ⟨_,_,_,_,_,_,address,out,price,_⟩ := slices
  obtain ⟨_,_,payLimit,_,feeLimit⟩ := arithmetic approved bound
  have paid := (congrArg value out).trans (fieldValue payLimit).2.1
  have fee := (congrArg value price).trans (fieldValue feeLimit).2.1
  obtain ⟨eq,maxFee,positive,_⟩ := balance approved
  dsimp only
  rw [paid,fee]
  exact ⟨size,(congrArg value address).trans (readPacked recipient),rfl,rfl,eq.symm,
    positive,maxFee,fullIff approved⟩

#print axioms mappedIff
#print axioms approvedWords
#print axioms widths
#print axioms sameStatus
#print axioms matchingIff
#print axioms submissionIff
#print axioms changedRoot
#print axioms exactFields
#print axioms packetBudget

end Ghost.CoinAdmission
