import AdmissionWire

namespace Ghost.DataAdmission
open DataRecovery DataVisitor Recovery

-- The recovery package assigns natural labels to fixed-width public
-- words. Use the same embedding for the two native tip observations.
def tip (t : RevealEncoding.Tip) : Tip :=
  ⟨t.network,HeaderParse.integer t.hash⟩

structure RepresentsRow (s : Snapshot) (row : Record) : Prop where
  original : s.recordTip.hash.length = 32
  current : s.now.tip.hash.length = 32
  saved : tip s.recordTip = row.stored.tip
  state : s.spent = false ↔ row.stored.status = .unspent
  marker : HeaderParse.integer s.marker = row.item.marker
  chain : HeaderParse.integer s.chainId = row.chainId
  root : HeaderParse.integer s.root = row.root

theorem sameTip {left right : RevealEncoding.Tip} (width : left.hash.length = right.hash.length) :
    tip left = tip right ↔ left = right := by
  cases left
  cases right
  simp [tip,fixedNames width]

variable {pred : Predecessor} {network : Nat} {q : Plan} {g a b : Nat} {o : Inputs}
  {blocks : List InputBlock} {row : Record} {s : Snapshot}

variable {base : State} {prior : Spends}

theorem recordFields (aligned : Aligned base.index prior)
    (ok : (restore o pred network q base blocks).error = none)
    (found : row ∈ (restore o pred network q base blocks).rows) :
    row.stored.tip = (view q).tip ∧ row.chainId = q.chainId ∧ row.root = q.settledRoot := by
  have entries := (successRetainsSelection aligned ok).2
  rw [restore,((recordSuccess _ _ _).mp entries).2] at found
  obtain ⟨item,_,rfl⟩ := List.mem_map.mp found
  exact ⟨rfl,rfl,rfl⟩

theorem refreshed (aligned : Aligned base.index prior)
    (ok : (restore o pred network q base blocks).error = none)
    (found : row ∈ (restore o pred network q base blocks).rows)
    (rep : RepresentsRow s row) :
    Current s ↔ tip s.now.tip = (view q).tip ∧ row.item.marker ∉ prior.map Prod.fst ∧
      ∀ p, ¬Present o blocks row.item.marker p := by
  rw [Current,←sameTip (rep.current.trans rep.original.symm),rep.saved,
    (recordFields aligned ok found).1,rep.state]
  apply and_congr_right
  intro _
  constructor
  · intro held
    have missing : ∀ p, ¬((row.item.marker,p) ∈ prior ∨ Present o blocks row.item.marker p) := by
      intro p spend
      obtain ⟨i,reported⟩ := (purposeFromWire aligned ok found).mpr spend
      have bad := congrArg Prod.fst (freshRead.mp reported).2
      simp [held] at bad
    refine ⟨?_,fun p present => missing p (.inr present)⟩
    intro mem
    obtain ⟨⟨m,p⟩,member,eq⟩ := List.mem_map.mp mem
    change m = row.item.marker at eq
    exact missing p (.inl (eq ▸ member))
  · intro absent
    have reported := (unspentFromWire aligned ok found).mpr absent
    exact congrArg Prod.fst (freshRead.mp reported).2

theorem currentIff (ok : (restore o pred network q (genesis g a b) blocks).error = none)
    (found : row ∈ (restore o pred network q (genesis g a b) blocks).rows)
    (rep : RepresentsRow s row) :
    Current s ↔ tip s.now.tip = (view q).tip ∧ ∀ p, ¬Present o blocks row.item.marker p := by
  simpa using refreshed initialAligned ok found rep

theorem releaseFromWire (ok : (restore o pred network q (genesis g a b) blocks).error = none)
    (found : row ∈ (restore o pred network q (genesis g a b) blocks).rows)
    (rep : RepresentsRow s row) (t : Terms) :
    (run (release s t)).reason = none ↔ tip s.now.tip = (view q).tip ∧
      (∀ p, ¬Present o blocks (HeaderParse.integer s.marker) p) ∧
      InRange t.fee ∧ s.owns = true ∧ Quoted s t := by
  rw [releaseIff,currentIff ok found rep,rep.marker,and_assoc]

theorem holdFromWire (ok : (restore o pred network q (genesis g a b) blocks).error = none)
    (found : row ∈ (restore o pred network q (genesis g a b) blocks).rows)
    (rep : RepresentsRow s row) (ask : Question) :
    (run (hold s ask)).reason = none ↔ tip s.now.tip = (view q).tip ∧
      (∀ p, ¬Present o blocks (HeaderParse.integer s.marker) p) ∧
      ask.valid = true ∧ Matches s ask ∧ s.owns = true := by
  rw [holdIff,currentIff ok found rep,rep.marker,and_assoc]

theorem retainedSpend {p : Nat} (aligned : Aligned base.index prior)
    (ok : (restore o pred network q base blocks).error = none)
    (found : row ∈ (restore o pred network q base blocks).rows)
    (rep : RepresentsRow s row) (present : Present o blocks row.item.marker p)
    (same : tip s.now.tip = (view q).tip) (t : Terms) (ask : Question) :
    run (release s t) = ⟨some .spent,[]⟩ ∧ run (hold s ask) = ⟨some .spent,[]⟩ := by
  have current := (sameTip (rep.current.trans rep.original.symm)).mp
    (same.trans (rep.saved.trans (recordFields aligned ok found).1).symm)
  have spent : s.spent = true := by
    cases e : s.spent with
    | true => rfl
    | false => exact False.elim (((refreshed aligned ok found rep).mp ⟨current,e⟩).2.2 p present)
  exact alreadySpent current spent t ask

-- Both successful suffixes start at the same saved boundary. Every
-- saved opening keeps its slot. A spend on the old suffix stops both
-- public operations. On the new branch they depend on the retained
-- prefix and replacement receipts, plus each operation's local gates.
theorem replacement {r : Plan} {other : List InputBlock} {i p : Nat} {x : Opening}
    (aligned : Aligned base.index prior)
    (left : (restore o pred network q base blocks).error = none)
    (right : (restore o pred network r base other).error = none)
    (old : q.height = base.boundary.height) (same : r.height = base.boundary.height)
    (hit : base.scan.items[i]? = some x) (present : Present o blocks x.marker p) :
    ∃ u v, (restore o pred network q base blocks).rows[i]? = some u ∧
      (restore o pred network r base other).rows[i]? = some v ∧ u.item = x ∧ v.item = x ∧
      ∀ a b, RepresentsRow a u → RepresentsRow b v →
        tip a.now.tip = (view q).tip → tip b.now.tip = (view r).tip →
        ∀ t ask, run (release a t) = ⟨some .spent,[]⟩ ∧ run (hold a ask) = ⟨some .spent,[]⟩ ∧
        ((run (release b t)).reason = none ↔ x.marker ∉ prior.map Prod.fst ∧
          (∀ j, ¬Present o other x.marker j) ∧ InRange t.fee ∧ b.owns = true ∧ Quoted b t) ∧
        ((run (hold b ask)).reason = none ↔ x.marker ∉ prior.map Prod.fst ∧
          (∀ j, ¬Present o other x.marker j) ∧ ask.valid = true ∧ Matches b ask ∧ b.owns = true) := by
  obtain ⟨u,v,first,last,ux,vx,_⟩ := replaced aligned left right old same hit
  refine ⟨u,v,first,last,ux,vx,?_⟩
  intro a b saved fresh now newTip t ask
  have before := List.mem_of_getElem? first
  have after := List.mem_of_getElem? last
  have oldSpend := retainedSpend aligned left before saved (ux.symm ▸ present : Present o blocks u.item.marker p)
    now t ask
  refine ⟨oldSpend.1,oldSpend.2,?_⟩
  rw [releaseIff,holdIff,refreshed aligned right after fresh,vx]
  simp [newTip,and_assoc]

-- A complete same-tip handoff requires that the opaque proving operation
-- returned the public statement requested by the caller.
theorem receiptToPacket {t : Terms} {observed : RevealEncoding.Data}
    (ok : (restore o pred network q (genesis g a b) blocks).error = none)
    (found : row ∈ (restore o pred network q (genesis g a b) blocks).rows)
    (rep : RepresentsRow s row) (bound : observed = handoff s s t) (width : Widths s t)
    (digest : HeaderParse.Bytes → HeaderParse.Bytes) (proof bytes : HeaderParse.Bytes)
    (ticket : RevealEncoding.Pending) :
    ((run (release s t)).reason = none ∧ observed.tracked digest proof = .ok (bytes,ticket)) ↔
      Source o (blocks.take q.height) row.item ∧
      tip s.now.tip = (view q).tip ∧ (∀ p, ¬Present o blocks row.item.marker p) ∧
      InRange t.fee ∧ s.owns = true ∧ s.now.quote .data t.fee.val = .ok t.fee ∧
      proof.length ≤ 1638400 ∧ bytes = observed.packet proof ∧
      ticket.network = s.now.tip.network ∧ ticket.hash = digest bytes := by
  constructor
  · rintro ⟨launch,encoded⟩
    obtain ⟨current,range,owner,_⟩ := (releaseIff _ _).mp launch
    obtain ⟨same,clear⟩ := (currentIff ok found rep).mp current
    exact ⟨(endToEnd ok found).1,same,clear,range,owner,
      (singleTip bound width launch _ _ _ _).mp encoded⟩
  · rintro ⟨_,same,clear,range,owner,priced,rest⟩
    have launch := (releaseIff s t).mpr
      ⟨(currentIff ok found rep).mpr ⟨same,clear⟩,range,owner,_,priced⟩
    exact ⟨launch,(singleTip bound width launch _ _ _ _).mpr ⟨priced,rest⟩⟩

-- A previously built public statement can be encoded against a newly
-- refreshed record. Read back the selected chain, marker and root from
-- the actual submission bytes and recover the fee and purpose requested.
theorem selectedBytes {made : Snapshot} {t : Terms} {observed : RevealEncoding.Data}
    (aligned : Aligned base.index prior)
    (ok : (restore o pred network q base blocks).error = none)
    (found : row ∈ (restore o pred network q base blocks).rows)
    (rep : RepresentsRow s row) (bound : observed = handoff made s t) (width : Widths made t)
    {digest : HeaderParse.Bytes → HeaderParse.Bytes} {proof bytes : HeaderParse.Bytes}
    {ticket : RevealEncoding.Pending} (success : observed.tracked digest proof = .ok (bytes,ticket)) :
    bytes.length = 1638747 ∧ HeaderParse.integer ((bytes.drop 3).take 8) = q.chainId ∧
    HeaderParse.integer ((bytes.drop 11).take 32) = row.item.marker ∧
    HeaderParse.integer ((bytes.drop 43).take 32) = q.settledRoot ∧
    (bytes.drop 75).take 32 = List.replicate 31 0 ++ [RevealEncoding.purposeCode t.purpose] ∧
    (bytes.drop 107).take 20 = t.party ∧ (bytes.drop 159).take 32 = RevealEncoding.feeWord t.fee ∧
    (bytes.drop 1638591).take 32 = s.fingerprint ∧ row.item.marker ∉ prior.map Prod.fst ∧
    ∀ p, ¬Present o blocks row.item.marker p := by
  obtain ⟨current,⟨_,id,root,marker,cf⟩,_,size,packet,_⟩ :=
    (submissionIff bound width _ _ _ _).mp success
  obtain ⟨_,chain,selected⟩ := recordFields aligned ok found
  have slices := packetFields bound width proof
  rw [← packet] at slices
  simp only [RevealEncoding.widths,List.cons_append,List.nil_append,RevealEncoding.splitBytes,
    List.drop_drop,List.cons.injEq] at slices
  obtain ⟨_,_,chainBytes,markerBytes,rootBytes,purpose,party,_,fee,_⟩ := slices
  have fixed : observed.Widths := bound.symm ▸ packetWidths s width
  have fingerprint := (RevealEncoding.dataTail observed proof fixed size).1
  rw [← packet] at fingerprint
  refine ⟨packet ▸ RevealEncoding.dataLength observed proof fixed size,?_,?_,?_,?_,party,fee,?_,
    ((refreshed aligned ok found rep).mp current).2⟩
  · exact (congrArg HeaderParse.integer (chainBytes.trans id)).trans (rep.chain.trans chain)
  · exact (congrArg HeaderParse.integer (markerBytes.trans marker)).trans rep.marker
  · exact (congrArg HeaderParse.integer (rootBytes.trans root)).trans (rep.root.trans selected)
  · exact purpose.trans (RevealEncoding.purposeWord t.purpose).symm
  · exact fingerprint.trans ((congrArg RevealEncoding.Data.cf bound).trans cf)

#print axioms sameTip
#print axioms recordFields
#print axioms refreshed
#print axioms currentIff
#print axioms releaseFromWire
#print axioms holdFromWire
#print axioms retainedSpend
#print axioms replacement
#print axioms receiptToPacket
#print axioms selectedBytes

end Ghost.DataAdmission
