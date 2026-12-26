import CoinScan

namespace Ghost.CoinRecovery
open Ghost.Recovery

structure Session where
  network : Nat
  chainID : Nat
  saved : Saved
  deriving DecidableEq

def initial (network chainID genesis : Nat) : Session :=
  ⟨network,chainID,⟨⟨0,genesis⟩,{},none⟩⟩

def Chain.cut (c : Chain) := c.tip.height - 2

def trial (s : Session) (c : Chain) (bs : List Packet) :=
  execute c.cut s.saved bs

structure History where
  scope : Context
  view : View
  data : Local
  deriving DecidableEq

def report (id : Nat) (c : Chain) (t : Trial) : History :=
  ⟨⟨c.network,c.tip.hash,id⟩,
    ⟨t.live.progress.log,c.tip.height,t.staged.settled,t.live.progress.earlier⟩,t.live.data⟩

inductive Answer where
  | failed (e : Failure)
  | history (h : History)
  deriving DecidableEq

def Answer.success : Answer → Bool
  | .failed _ => false
  | .history _ => true

def eligible (s : Session) (c : Chain) : Bool :=
  c.network == s.network && decide (s.saved.last.height ≤ c.cut)

-- This separates the order of rejection from the total fold that models
-- a successful scan. No partial fold is exposed to callers on failure.
def rejection (s : Session) (c : Chain) (bs : List Packet) : Option Failure :=
  if !eligible s c then some ⟨.context,0,0⟩
  else (publicCheck c s.saved.last s.saved.snapshot.progress bs).or
    (if (trial s c bs).live.data.book.conflict then some ⟨.conflict,0,bs.length⟩ else none)

def refresh (s : Session) (c : Chain) (bs : List Packet) : Session × Answer :=
  match rejection s c bs with
  | some e => (s,.failed e)
  | none =>
    let t := trial s c bs
    ({s with saved := t.staged},.history (report s.chainID c t))

theorem successIff (s : Session) (c : Chain) (bs : List Packet) :
    (refresh s c bs).2.success = true ↔
      eligible s c = true ∧ publicCheck c s.saved.last s.saved.snapshot.progress bs = none ∧
      (trial s c bs).live.data.book.conflict = false := by
  cases ready : eligible s c <;>
    cases check : publicCheck c s.saved.last s.saved.snapshot.progress bs <;>
    cases conflict : (trial s c bs).live.data.book.conflict <;>
      simp [refresh,rejection,ready,check,conflict,Answer.success]

theorem acceptedIff (s : Session) (c : Chain) (bs : List Packet)
    (bounded : c.tip.height ≤ maxHeight) :
    (refresh s c bs).2.success = true ↔
      c.network = s.network ∧ s.saved.last.height ≤ c.tip.height - 2 ∧
      (c.tip.height = 0 → c.genesis = some (true,true)) ∧
      consistent c.selection s.saved.last ∧ Linked s.saved.last (bs.map Packet.block) c.tip ∧
      (∀ b ∈ bs, consistent c.selection b.atBlock) ∧ evidence s.saved.snapshot.progress bs ∧
      (collect s.saved.snapshot.data.book (bs.flatMap Packet.decisions)).conflict = false := by
  rw [successIff,publicIff _ _ _ _ bounded,trial,(scanProjections ..).2]
  simp [eligible,Chain.cut,and_assoc]

theorem commitOnly {s : Session} {c : Chain} {bs : List Packet}
    (ok : (refresh s c bs).2.success = true) :
    refresh s c bs =
      ({s with saved := (trial s c bs).staged},.history (report s.chainID c (trial s c bs))) := by
  unfold refresh at *
  cases e : rejection s c bs <;> simp [e,Answer.success] at *

theorem rollback {s : Session} {c : Chain} {bs : List Packet} {e : Failure}
    (failed : (refresh s c bs).2 = .failed e) :
    (refresh s c bs).1 = s := by
  unfold refresh at *
  cases why : rejection s c bs <;> simp [why] at *

theorem rollbackLeaves {s : Session} {c : Chain} {bs : List Packet} {e : Failure}
    {low : LowIndex} {base final : Leaves} {partialLog : Ledger}
    (failed : (refresh s c bs).2 = .failed e)
    (mutations : Appends low base partialLog final) :
    (refresh s c bs).1 = s ∧ rewindTo low final base.length = base := by
  exact ⟨rollback failed,undoTrial mutations⟩

theorem wrongSession (s : Session) (c : Chain) (bs : List Packet)
    (bad : c.network ≠ s.network ∨ c.tip.height - 2 < s.saved.last.height) :
    refresh s c bs = (s,.failed ⟨.context,0,0⟩) := by
  have no : eligible s c = false := by
    simp [eligible,Chain.cut]
    omega
  simp [refresh,rejection,no]

theorem publicFirst {s : Session} {c : Chain} {bs : List Packet} {e : Failure}
    (ready : eligible s c = true)
    (bad : publicCheck c s.saved.last s.saved.snapshot.progress bs = some e) :
    refresh s c bs = (s,.failed e) := by
  simp [refresh,rejection,ready,bad]

theorem conflictLast {s : Session} {c : Chain} {bs : List Packet}
    (ready : eligible s c = true)
    (checked : publicCheck c s.saved.last s.saved.snapshot.progress bs = none)
    (bad : (collect s.saved.snapshot.data.book (bs.flatMap Packet.decisions)).conflict = true) :
    refresh s c bs = (s,.failed ⟨.conflict,0,bs.length⟩) := by
  simp only [refresh,rejection,ready,checked,trial,(scanProjections ..).2,bad]
  rfl

theorem tipStamped {s : Session} {c : Chain} {bs : List Packet} {h : History}
    (ok : (refresh s c bs).2 = .history h) :
    h.scope = ⟨c.network,c.tip.hash,s.chainID⟩ ∧
    h.view.log = s.saved.snapshot.progress.log ++ logs (bs.map Packet.block) ∧
    h.data.book = collect s.saved.snapshot.data.book (bs.flatMap Packet.decisions) := by
  have success : (refresh s c bs).2.success = true := by rw [ok]; rfl
  rw [commitOnly success] at ok
  cases ok
  exact ⟨rfl,markerHistory ..,(scanProjections ..).2⟩

theorem usedSinceSave {s : Session} {c : Chain} {bs : List Packet} {h : History} {coin : Coin}
    (ok : (refresh s c bs).2 = .history h)
    (used : spent (logs (bs.map Packet.block)) coin.marker = true) :
    status h.view coin = .spent := by
  simp [status,(tipStamped ok).2.1,spendThroughTip,used]

theorem successfulRange {s : Session} {c : Chain} {bs : List Packet}
    (bounded : c.tip.height ≤ maxHeight) (ok : (refresh s c bs).2.success = true) :
    c.tip.height = s.saved.last.height + bs.length := by
  have linked := ((acceptedIff _ _ _ bounded).mp ok).2.2.2.2.1
  simpa using covers linked

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.successIff
#print axioms Ghost.CoinRecovery.acceptedIff
#print axioms Ghost.CoinRecovery.commitOnly
#print axioms Ghost.CoinRecovery.rollback
#print axioms Ghost.CoinRecovery.rollbackLeaves
#print axioms Ghost.CoinRecovery.wrongSession
#print axioms Ghost.CoinRecovery.publicFirst
#print axioms Ghost.CoinRecovery.conflictLast
#print axioms Ghost.CoinRecovery.tipStamped
#print axioms Ghost.CoinRecovery.usedSinceSave
#print axioms Ghost.CoinRecovery.successfulRange
