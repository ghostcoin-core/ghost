import WireBytes

namespace Ghost.CoinVisitor
open HeaderParse CoinRecovery Recovery

def packets (o : Inputs) (bs : List InputBlock) := bs.map (packet o)
def restore (o : Inputs) (s : Session) (c : Chain) (bs : List InputBlock) :=
  refresh s c (packets o bs)
def ledger (o : Inputs) (bs : List InputBlock) := logs ((packets o bs).map Packet.block)
def Seen (o : Inputs) (bs : List InputBlock) (m : Nat) :=
  ∃ b ∈ bs, ∃ p, SpendAt o b m p
def Parsed (o : Inputs) (bs : List InputBlock) :=
  ∀ b ∈ bs, (packet o b).receipts = true

variable {o : Inputs} {s : Session} {c : Chain} {bs : List InputBlock} {h : History}

theorem checkedAll {ps : List Packet} {progress} (ok : evidence progress ps)
    {p : Packet} (mem : p ∈ ps) : ∃ state, verified state p := by
  induction ps generalizing progress with
  | nil => contradiction
  | cons q ps ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,ok.1⟩
    · exact ih ok.2 later

theorem checkedBatch (bounded : c.tip.height ≤ maxHeight)
    (ok : (restore o s c bs).2.success = true) :
    evidence s.saved.snapshot.progress (packets o bs) :=
  ((acceptedIff _ _ _ bounded).mp ok).2.2.2.2.2.2.1

theorem allParsed (bounded : c.tip.height ≤ maxHeight)
    (ok : (restore o s c bs).2.success = true) : Parsed o bs := by
  intro b mem
  obtain ⟨_,verified⟩ := checkedAll (checkedBatch bounded ok) (List.mem_map_of_mem mem)
  exact verified.2.2.1

theorem accepted (read : (restore o s c bs).2 = .history h) :
    (restore o s c bs).2.success = true := by rw [read]; rfl

theorem allRoots (bounded : c.tip.height ≤ maxHeight)
    (read : (restore o s c bs).2 = .history h) {b} (mem : b ∈ bs) :
    o.root b.raw = b.receiptRoot ∧ ∃ rs, ReceiptRead.FromBlock o.account o.tags b.raw rs ∧
      (packet o b).records = rs.map (lower o) := by
  have present : (recoveredRows o b).isSome = true := allParsed bounded (accepted read) b mem
  obtain ⟨rs,ok⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨equal,parse⟩ := rootAndOrder.mp ok
  exact ⟨equal,rs,parse,(packetOrder ok).2⟩

theorem badBatch {b} :
    (packet o b).receipts = false ↔ o.root b.raw ≠ b.receiptRoot ∨
      ¬ ∃ rs, ReceiptRead.FromBlock o.account o.tags b.raw rs := by
  rw [← Bool.not_eq_true]
  change (recoveredRows o b).isSome ≠ true ↔ _
  rw [ne_eq,Option.isSome_iff_exists]
  simp only [rootAndOrder,exists_and_left]
  by_cases eq : o.root b.raw = b.receiptRoot <;> simp [eq]

theorem receiptFirst {b : InputBlock} (prev : Boundary) (st : Progress)
    (room : prev.height < maxHeight) (header : b.header = true)
    (height : b.atBlock.height = prev.height + 1) (parent : b.parent = prev.hash)
    (selected : compatible c.selection b.atBlock = true) (roots : b.recovered = true)
    (bad : (packet o b).receipts = false) :
    gate c prev st (packet o b) = some .receipts := by
  simp [gate,ensure,room,show (packet o b).header = true from header,
    show (packet o b).recovered = true from roots,bad,
    show (packet o b).parent = prev.hash from parent,
    show (packet o b).atBlock = b.atBlock from rfl,selected,height]

theorem noPartial (bounded : c.tip.height ≤ maxHeight) {b} (mem : b ∈ bs)
    (bad : (packet o b).receipts = false) :
    (∃ e, (restore o s c bs).2 = .failed e) ∧ (restore o s c bs).1 = s := by
  cases eq : (restore o s c bs).2 with
  | failed e => exact ⟨⟨e,rfl⟩,rollback eq⟩
  | history h =>
    have := allParsed bounded (accepted eq) _ mem
    simp [this] at bad

theorem entryIff {b : InputBlock} (ok : (packet o b).receipts = true) (m p : Nat) :
    (m,p) ∈ (packet o b).block.entries ↔ SpendAt o b m p := by
  change (m,p) ∈ (packet o b).records.flatMap addition ↔ _
  rw [List.mem_flatMap,← markBytes]
  constructor
  · rintro ⟨row,member,put⟩
    obtain ⟨r,emitted,rfl⟩ := (loweredIff ok row).mp member
    exact ⟨r,emitted,put⟩
  · rintro ⟨r,emitted,put⟩
    exact ⟨_,(loweredIff ok _).mpr ⟨r,emitted,rfl⟩,put⟩

theorem ledgerIff (parsed : Parsed o bs) (m p : Nat) :
    (m,p) ∈ ledger o bs ↔ ∃ b ∈ bs, SpendAt o b m p := by
  simp only [ledger,packets,logs,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨_,⟨b,member,rfl⟩,rfl⟩,put⟩
    exact ⟨_,member,(entryIff (parsed b member) m p).mp put⟩
  · rintro ⟨b,member,put⟩
    exact ⟨_,⟨_,⟨b,member,rfl⟩,rfl⟩,(entryIff (parsed b member) m p).mpr put⟩

theorem seenIff (parsed : Parsed o bs) (m : Nat) :
    spent (ledger o bs) m = true ↔ m ≠ 0 ∧ Seen o bs m := by
  rw [spendIff]
  simp only [ledgerIff parsed,Seen]
  exact and_congr_right fun _ => by
    constructor
    · rintro ⟨p,b,member,put⟩; exact ⟨b,member,p,put⟩
    · rintro ⟨b,member,p,put⟩; exact ⟨p,b,member,put⟩

theorem tipStatus (bounded : c.tip.height ≤ maxHeight)
    (read : (restore o s c bs).2 = .history h) (coin : Coin) :
    status h.view coin = .spent ↔
      spent s.saved.snapshot.progress.log coin.marker = true ∨
      (coin.marker ≠ 0 ∧ Seen o bs coin.marker) := by
  rw [spentIff,← spendIff,(tipStamped read).2.1,spendThroughTip,Bool.or_eq_true]
  exact or_congr_right (seenIff (allParsed bounded (accepted read)) _)

theorem uniqueAtTip (bounded : c.tip.height ≤ maxHeight)
    (read : (restore o s c bs).2 = .history h)
    (unique : (s.saved.snapshot.progress.log.map Prod.fst).Nodup) :
    (h.view.log.map Prod.fst).Nodup := by
  rw [(tipStamped read).2.1,← allSpends]
  exact uniqueSpends _ _ unique (checkedBatch bounded (accepted read))

#print axioms checkedAll
#print axioms checkedBatch
#print axioms allParsed
#print axioms accepted
#print axioms allRoots
#print axioms badBatch
#print axioms receiptFirst
#print axioms noPartial
#print axioms entryIff
#print axioms ledgerIff
#print axioms seenIff
#print axioms tipStatus
#print axioms uniqueAtTip

end Ghost.CoinVisitor
