import PayPacket

namespace Ghost.CoinAdmission
open CoinRecovery Recovery

def context (tip : RevealEncoding.Tip) (id : Nat) : Context :=
  ⟨tip.network,value tip.hash,id⟩

-- Recovery stores a public commitment label, occurrence, marker, value
-- and successor number. The path token and ownership observation are
-- supplied separately, as in the native owned_at query.
structure Represents (s : Snapshot) (h : History) : Prop where
  member : s.coin ∈ h.data.book.coins
  stamped : context s.recordTip s.recordChain = h.scope
  state : s.state = status h.view s.coin

def OtherChecks (s : Snapshot) (t : Terms) (h : History) :=
  s.now.tip = s.recordTip ∧ t.chain = s.recordChain ∧ s.coin.amount ≠ 0 ∧
  (∃ a, choose h.view.tip s.coin.height h.view.current h.view.earlier[s.coin.tree]? = some a) ∧
  s.opening = some (s.coin.leaf,s.coin.marker) ∧ s.coin.marker ≠ 0 ∧
  s.price = .ok s.fee ∧ s.path ≠ none ∧ Within s t

variable {s made fresh : Snapshot} {t : Terms} {h : History}
  {session : Session} {c : Chain} {bs : List Packet}

theorem readAtTip (record : Represents s h) (ok : (run (approval s t)).error = none) :
    ∃ p, ownedAt h.scope (context s.now.tip t.chain) (status h.view s.coin) s.path =
      some (some (s.selected,p)) := by
  obtain ⟨⟨⟨tip,id,a,found⟩,_,_,_,path⟩,_⟩ := (approvalIff _ _).mp ok
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp path
  refine ⟨p,(ownedIff ..).mpr ⟨?_,?_,hp⟩⟩
  · rw [tip,id,record.stamped]
  · rw [← record.state,Snapshot.selected,found]

theorem selectedRoot (record : Represents s h) (ok : (run (approval s t)).error = none) :
    spent h.view.log s.coin.marker = false ∧ s.coin.amount ≠ 0 ∧
      (h.view.earlier[s.coin.tree]? = some s.selected ∨
       (h.view.earlier[s.coin.tree]? = none ∧ h.view.current = some s.selected)) ∧
      s.coin.height ≤ s.selected.height ∧ s.selected.height + 2 ≤ h.view.tip := by
  obtain ⟨_,path⟩ := readAtTip record ok
  exact (ownedEvidence path).2.2

theorem approvedAt (record : Represents s h) (t : Terms) :
    (run (approval s t)).error = none ↔
      spent h.view.log s.coin.marker = false ∧ OtherChecks s t h := by
  rw [approvalIff]
  constructor
  · rintro ⟨⟨⟨tip,id,a,atRoot⟩,opened,nz,price,path⟩,within⟩
    obtain ⟨clear,positive,selected⟩ := (CoinRecovery.settledIff _ _ _).mp
      (record.state.symm.trans atRoot)
    exact ⟨clear,tip,id,positive,⟨a,selected⟩,opened,nz,price,path,within⟩
  · rintro ⟨clear,tip,id,positive,⟨a,selected⟩,opened,nz,price,path,within⟩
    have root := (CoinRecovery.settledIff _ _ _).mpr ⟨clear,positive,selected⟩
    exact ⟨⟨⟨tip,id,a,record.state.trans root⟩,opened,nz,price,path⟩,within⟩

theorem fromRefresh (read : (refresh session c bs).2 = .history h) (record : Represents s h)
    (t : Terms) :
    (run (approval s t)).error = none ↔
      spent session.saved.snapshot.progress.log s.coin.marker = false ∧
      spent (logs (bs.map Packet.block)) s.coin.marker = false ∧ OtherChecks s t h := by
  rw [approvedAt record,(tipStamped read).2.1,spendThroughTip]
  simp [and_assoc]

-- The older unretained suffix disappears from the exact eligibility
-- condition when the next successful refresh follows another branch.
theorem replacement {old : Chain} {previous : List Packet}
    (bounded : old.tip.height ≤ maxHeight) (current : c.tip.height ≤ maxHeight)
    (earlier : (refresh session old previous).2.success = true)
    (read : (refresh (refresh session old previous).1 c bs).2 = .history h)
    (base : consistent c.selection session.saved.last)
    (known : ∀ b ∈ reusable session old previous, consistent c.selection b.atBlock)
    (record : Represents s h) (t : Terms) :
    (refresh session c (reusable session old previous ++ bs)).2 = .history h ∧
    ((run (approval s t)).error = none ↔
      spent session.saved.snapshot.progress.log s.coin.marker = false ∧
      spent (logs ((reusable session old previous).map Packet.block)) s.coin.marker = false ∧
      spent (logs (bs.map Packet.block)) s.coin.marker = false ∧ OtherChecks s t h) := by
  have success : (refresh (refresh session old previous).1 c bs).2.success = true := by rw [read]; rfl
  rw [twoScans bounded current earlier success base known] at read
  refine ⟨read,?_⟩
  rw [fromRefresh read record,List.map_append,joins,spendThroughTip]
  simp [and_assoc]

theorem replacementSpend {r : Reply} {x : RevealEncoding.Coin}
    (read : (refresh session c bs).2 = .history h) (record : Represents fresh h)
    (used : spent (logs (bs.map Packet.block)) fresh.coin.marker = true)
    (tip : fresh.now.tip = fresh.recordTip) (chain : t.chain = fresh.recordChain)
    (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (digest : Bytes → Bytes) (proof : Bytes) :
    run (approval fresh t) = ⟨some (.chain .spent),[]⟩ ∧
      ∀ bytes ticket, x.tracked digest proof ≠ .ok (bytes,ticket) := by
  have usedNow := record.state.trans (usedSinceSave read used)
  refine ⟨spentFirst tip chain usedNow,?_⟩
  intro bytes ticket ok
  have valid : x.Widths := observed.symm ▸ widths made fresh t wf
  have matched := ((RevealEncoding.coinTracked _ _ _ _ _ valid).mp ok).1.1
  obtain ⟨_,_,_,⟨root,actual⟩,_⟩ := matched
  rw [observed] at actual
  change mapped fresh.state = .settled root at actual
  rw [usedNow] at actual
  cases actual

-- Both phases, including the post-prover reserved-field check. A quote
-- for creation and a re-price at submission are independent observations.
theorem historyToPacket {r : Reply} {x : RevealEncoding.Coin}
    (read : (refresh session c bs).2 = .history h) (record : Represents made h)
    (a : Checked made) (b : Checked fresh) (id : t.chain < 256^8)
    (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : RevealEncoding.Pending) :
    ((run (approval made t)).error = none ∧ post r = none ∧
      x.tracked digest proof = .ok (bytes,ticket)) ↔
      spent session.saved.snapshot.progress.log made.coin.marker = false ∧
      spent (logs (bs.map Packet.block)) made.coin.marker = false ∧ OtherChecks made t h ∧
      r.success = true ∧ r.tag ≠ List.replicate 16 0 ∧ r.nextMarker ≠ List.replicate 32 0 ∧
      Matching made fresh t ∧ RootAccepted made fresh ∧ Quoted made fresh ∧
      proof.length ≤ 1638400 ∧ bytes = x.packet proof ∧
      ticket.network = fresh.now.tip.network ∧ ticket.hash = digest bytes := by
  rw [fromRefresh read record,postIff,submissionIff a b id wf observed]
  simp only [and_assoc]

#print axioms readAtTip
#print axioms selectedRoot
#print axioms approvedAt
#print axioms fromRefresh
#print axioms replacement
#print axioms replacementSpend
#print axioms historyToPacket

end Ghost.CoinAdmission
