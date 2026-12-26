import WireOrder

namespace Ghost.CoinVisitor
open CoinRecovery Recovery CoinAdmission
open ReceiptRead (part)

variable {o : Inputs} {s : Session} {c : Chain} {bs : List InputBlock} {h : History}
  {made fresh : Snapshot} {t : Terms} {r : Reply} {x : RevealEncoding.Coin}

def Opened (o : Inputs) (b : InputBlock) (row : ReceiptRead.Record) (coin : Coin) :=
  Emitted o b row ∧ inspectNote b.atBlock.height (lower o row) = .keep coin

theorem openingSource (parsed : Parsed o bs) (coin : Coin) :
    Source (packets o bs) coin ↔ ∃ b ∈ bs, ∃ row, Opened o b row coin := by
  constructor
  · rintro ⟨p,mem,row,entry,decision⟩
    obtain ⟨b,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨r,emitted,rfl⟩ := (loweredIff (parsed b member) row).mp entry
    exact ⟨b,member,r,emitted,decision⟩
  · rintro ⟨b,member,row,emitted,decision⟩
    exact ⟨_,List.mem_map_of_mem member,_,
      (loweredIff (parsed b member) _).mpr ⟨row,emitted,rfl⟩,decision⟩

theorem retainedOrRaw (bounded : c.tip.height ≤ maxHeight)
    (read : (restore o s c bs).2 = .history h) (record : Represents made h) :
    made.coin ∈ s.saved.snapshot.data.book.coins ∨
      ∃ b ∈ bs, ∃ row, Opened o b row made.coin := by
  rw [← openingSource (allParsed bounded (accepted read))]
  exact fromDecision read record

-- The public commit amount and salt are byte strings in the original
-- log. A reveal only supplies a remainder note and a separate payout.
def CommitData (o : Inputs) (b : InputBlock) (a : ReceiptRead.Appended) (total salt : Nat) :=
  ∃ j i l, Origin o b j i l ∧ l.topics = [o.tags.commit] ∧ l.data.length = 468 ∧
    a.tree = HeaderParse.integer (part l.data 0 4) ∧
    a.position = HeaderParse.integer (part l.data 4 4) ∧ a.leaf = part l.data 8 32 ∧
    part l.data 40 32 = pack 32 total ∧ a.note = part l.data 72 380 ∧
    part l.data 452 16 = pack 16 salt

theorem paidCommit {b a v total salt} (source : Emitted o b (.commit a v))
    (valueEq : HeaderParse.integer v = total)
    (saltEq : HeaderParse.integer (a.salt.getD []) = salt) : CommitData o b a total salt := by
  obtain ⟨j,i,l,origin,tags,size,tree,pos,leaf,rfl,note,carried⟩ := commitBytes source
  rw [carried,Option.getD_some] at saltEq
  have amount := fixedWord (byteWidth (d := l.data) (i := 40) (n := 32) (by omega))
  have beside := fixedWord (byteWidth (d := l.data) (i := 452) (n := 16) (by omega))
  rw [valueEq] at amount
  rw [saltEq] at beside
  exact ⟨j,i,l,origin,tags,size,tree,pos,leaf,amount.symm,note,beside.symm⟩

theorem rawOpening {b row coin} (source : Opened o b row coin) :
    let a := appended row
    a.tree = coin.tree ∧ a.position = coin.position ∧ a.leaf = pack 32 coin.leaf ∧
      b.atBlock.height = coin.height ∧
      ∃ n, readNote (attempts o a) = .opened n ∧ n.coinTag = true ∧
        n.rebuilt = some (coin.leaf,coin.marker) ∧ n.number = coin.number ∧ n.amount = coin.amount ∧
        ∀ bytes, row = .commit a bytes → CommitData o b a coin.amount n.salt := by
  obtain ⟨emitted,kept⟩ := source
  obtain ⟨n,m,reading,tag,agree,rebuilt,rfl⟩ := (openedIff ..).mp kept
  have width := (leafLabels emitted).2.2.1
  refine ⟨rfl,rfl,(fixedWord width).symm,rfl,n,reading,tag,rebuilt,rfl,rfl,?_⟩
  intro bytes eq
  cases row with
  | reveal => contradiction
  | commit a v =>
    change agreed (.commit _ _) n = true at agree
    simp only [agreed,Bool.and_eq_true,beq_iff_eq] at agree
    exact paidCommit emitted agree.2 agree.1

theorem authorizedAtTip (bounded : c.tip.height ≤ maxHeight)
    (read : (restore o s c bs).2 = .history h) (record : Represents made h) (terms : Terms) :
    (run (approval made terms)).error = none ↔
      spent s.saved.snapshot.progress.log made.coin.marker = false ∧
      ¬ Seen o bs made.coin.marker ∧ OtherChecks made terms h := by
  rw [CoinAdmission.fromRefresh read record]
  change (spent _ _ = false ∧ spent (ledger o bs) _ = false ∧ _) ↔ _
  rw [← Bool.not_eq_true (b := spent (ledger o bs) _),seenAtTip bounded (accepted read)]

theorem rawToPacket (bounded : c.tip.height ≤ maxHeight)
    (read : (restore o s c bs).2 = .history h) (record : Represents made h)
    (a : Checked made) (b : Checked fresh) (id : t.chain < 256^8)
    (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : RevealEncoding.Pending) :
    ((run (approval made t)).error = none ∧ post r = none ∧
      x.tracked digest proof = .ok (bytes,ticket)) ↔
      spent s.saved.snapshot.progress.log made.coin.marker = false ∧
      ¬ Seen o bs made.coin.marker ∧ OtherChecks made t h ∧
      r.success = true ∧ r.tag ≠ List.replicate 16 0 ∧ r.nextMarker ≠ List.replicate 32 0 ∧
      Matching made fresh t ∧ RootAccepted made fresh ∧ Quoted made fresh ∧
      proof.length ≤ 1638400 ∧ bytes = x.packet proof ∧
      ticket.network = fresh.now.tip.network ∧ ticket.hash = digest bytes := by
  rw [authorizedAtTip bounded read record,postIff,submissionIff a b id wf observed]
  simp only [and_assoc]

theorem rawBudget {network id genesis} (bounded : c.tip.height ≤ maxHeight)
    (read : (restore o (initial network id genesis) c bs).2 = .history h)
    (record : Represents made h) (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (bound : made.coin.amount ≤ limit) (recipient : t.recipient < 256^20)
    (approved : (run (approval made t)).error = none)
    {digest : Bytes → Bytes} {proof bytes : Bytes} {ticket : RevealEncoding.Pending}
    (sent : x.tracked digest proof = .ok (bytes,ticket)) :
    let paid := value ((bytes.drop 127).take 32)
    let fee := value ((bytes.drop 159).take 32)
    let total := paid + (request made t).change + fee
    0 < paid ∧ fee ≤ t.limit ∧ ((request made t).change = 0 ↔ t.partialAmount = none) ∧
    ¬ Seen o bs made.coin.marker ∧
    ∃ b ∈ bs, ∃ row, Opened o b row made.coin ∧
      (appended row).leaf = pack 32 made.coin.leaf ∧
      ∃ note, readNote (attempts o (appended row)) = .opened note ∧
        note.rebuilt = some (made.coin.leaf,made.coin.marker) ∧ note.amount = total ∧
        ∀ v, row = .commit (appended row) v → CommitData o b (appended row) total note.salt := by
  obtain ⟨_,_,_,_,balance,positive,priced,remainder⟩ :=
    packetBudget wf observed bound recipient approved sent
  have free := ((authorizedAtTip bounded read record t).mp approved).2.1
  obtain ⟨b,mem,row,source⟩ := (openingSource (allParsed bounded (accepted read)) _).mp
    (initialSource read record)
  obtain ⟨_,_,leaf,_,n,opened,_,rebuilt,_,amount,commit⟩ := rawOpening source
  dsimp only
  rw [balance]
  exact ⟨positive,priced,remainder,free,b,mem,row,source,leaf,n,opened,rebuilt,amount,commit⟩

#print axioms openingSource
#print axioms retainedOrRaw
#print axioms paidCommit
#print axioms rawOpening
#print axioms authorizedAtTip
#print axioms rawToPacket
#print axioms rawBudget

end Ghost.CoinVisitor
