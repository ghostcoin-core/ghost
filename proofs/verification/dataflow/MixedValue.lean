import MixedBounds

namespace Ghost.DataFlow

open Ghost.Opening (Holder nodeReserve)
open Ghost.NoteStock (balance Sound)
open Ghost.PrivateSettlement (Bounded)

def assets (q : Ledger) := balance q.coin.book.live + reserveOf q.files

structure Valid (q : Ledger) : Prop where
  coins : Sound q.coin.book
  files : Sound q.files
  funds : q.coin.state.pool.incoming = q.coin.state.pool.outgoing + assets q
  slots : q.coin.state.slots = []
  bounds : Bounded q.coin

variable {xs : List Holder} {p q u : Ledger} {room : Nat} {a : Item} {r : Block}

theorem origin {parent : Quote.Parent} (fit : parent.base < 2^128) : Valid (initial parent) :=
  by
    refine ⟨NoteStock.origin,NoteStock.origin,?_,rfl,PrivateSettlement.originBounds fit⟩
    change 0 = 0 + (0 + 0 * nodeReserve)
    rw [Nat.zero_mul]

theorem coinFunds (valid : Valid q) :
    q.coin.state.pool.outgoing + balance q.coin.book.live ≤ q.coin.state.pool.incoming := by
  rw [valid.funds]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem fileFunds {c : Close} (valid : Valid q) (yes : one xs p q r room (.close c) = some u) :
    q.coin.state.pool.outgoing + nodeReserve ≤ q.coin.state.pool.incoming := by
  have eq := (transition valid.files (taken yes).2.2.1).exactValue
  change reserveOf q.files + 0 = reserveOf u.files + nodeReserve at eq
  rw [valid.funds,assets]
  omega

theorem paidFrame {payer nonce label offer usage} (hdr : fits xs q r)
    (ok : admits xs p q r room (.store payer nonce label offer usage)) :
    ValueFlow.Block xs q.coin.state (writes r (.store payer nonce label offer usage))
      (account r q.coin.state (.store payer nonce label offer usage)) := by
  have funding := PrivateSettlement.commitAction (r := row r room (.store payer nonce label offer usage))
    hdr.1 (payer := payer) (nonce := nonce) (label := label) (o := offer) (usage := usage) ok.2
  have amount : offer.value = nodeReserve := ok.1
  change ValueFlow.Block xs q.coin.state
    (ValueFlow.metered payer r.miner offer usage (ValueFlow.deposit true payer offer.value))
    (account r q.coin.state (.store payer nonce label offer usage)) at funding
  rw [amount] at funding
  exact funding

theorem action (valid : Valid q) (hdr : fits xs q r) (yes : one xs p q r room a = some u) :
    ValueFlow.Block xs q.coin.state (writes r a) u.coin.state := by
  have ok := (taken yes).1
  have state : u.coin.state = account r q.coin.state a :=
    congrArg (fun s => s.coin.state) (taken yes).2.2.2
  rw [state]
  cases a with
  | coin j =>
    obtain ⟨_,visit,_⟩ := projected hdr yes
    exact PrivateSettlement.recognized visit valid.coins (coinFunds valid)
  | store _ _ _ _ _ => exact paidFrame hdr ok
  | close c =>
    have movement := ValueFlow.Posted.fee hdr.1 (fileFunds valid yes)
      (releasedExactly ok.1.2)
    have prog := ValueFlow.Program.more movement (.done _)
    rw [List.append_nil] at prog
    exact .unmetered prog

def Item.received (a : Item) := a.coinMove.gain + a.fileMove.received
def Item.released (a : Item) := a.coinMove.cost + a.fileMove.released

theorem changes (yes : one xs p q r room a = some u) :
    u.coin.state.pool.incoming = q.coin.state.pool.incoming + a.received ∧
    u.coin.state.pool.outgoing = q.coin.state.pool.outgoing + a.released ∧
    u.coin.state.retired = q.coin.state.retired + (burn r.base a + a.forfeit) ∧
    u.coin.state.slots = q.coin.state.slots := by
  have ok := (taken yes).1
  rw [(taken yes).2.2.2]
  cases a with
  | coin j => exact PrivateSettlement.movements r.miner r.base q.coin.state j
  | store payer nonce label offer usage =>
    have value : offer.value = nodeReserve := ok.1
    refine ⟨?_,rfl,rfl,rfl⟩
    change q.coin.state.pool.incoming + offer.value =
      q.coin.state.pool.incoming + (0 + nodeReserve)
    rw [value,Nat.zero_add]
  | close c =>
    refine ⟨rfl,?_,rfl,rfl⟩
    change q.coin.state.pool.outgoing + nodeReserve =
      q.coin.state.pool.outgoing + (0 + nodeReserve)
    rw [Nat.zero_add]

theorem combined (valid : Valid q) (yes : one xs p q r room a = some u) :
    assets q + a.received = assets u + a.released := by
  have coins := (NoteStock.step valid.coins (taken yes).2.1).exactValue
  have files := (transition valid.files (taken yes).2.2.1).exactValue
  unfold assets Item.received Item.released
  omega

theorem afterOne (valid : Valid q) (hdr : fits xs q r)
    (yes : one xs p q r room a = some u) : Valid u := by
  obtain ⟨gain,loss,_,slots⟩ := changes yes
  refine ⟨(NoteStock.step valid.coins (taken yes).2.1).valid,
    (transition valid.files (taken yes).2.2.1).valid,?_,slots.trans valid.slots,
    sameBounds valid.bounds hdr yes⟩
  rw [gain,loss,valid.funds, Nat.add_assoc,combined valid yes]
  omega

#print axioms origin
#print axioms coinFunds
#print axioms fileFunds
#print axioms paidFrame
#print axioms action
#print axioms changes
#print axioms combined
#print axioms afterOne

end Ghost.DataFlow
