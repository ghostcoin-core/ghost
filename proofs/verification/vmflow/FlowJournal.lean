import FlowEdits

namespace Ghost.VMFlow

open Ghost.Rollback (Reference Account project Database change applyEdit accountEdit put record)
open Ghost.VMCalls (Work copyRun save nestedScopes)

-- No user supplied journal trace. Derive the edits from the actual
-- dispatch states in the same order used for pricing.
def journal (p : Program) (a : Nat) : Nat → Machine → Work
  | 0,_ => .skip
  | fuel+1,s =>
    let head := actions p a s
    match step p s with
    | .next t => .pair head (journal p a fuel t)
    | .halt _ => head

variable {p : Program} {a : Nat} {base : Account} {s : Machine} {r : Reference} {budget fuel : Nat}
  {tr : Trace}

theorem mirrorRun (width : p.code.length+32 < 2^63) (profile : Covered p)
    (sync : Mirror p a base s.world (view r)) (ok : Valid p budget s)
    (done : run p fuel s = some tr) (success : tr.halt.why.success) :
    Mirror p a base tr.halt.world (view (copyRun r (journal p a fuel s))) := by
  induction fuel generalizing r s tr with
  | zero => contradiction
  | succ n ih =>
    have effect := mirrorStep sync ok
    have progress := stepExact width profile ok
    cases result : step p s with
    | halt h =>
      simp only [run,result,Option.some.injEq] at done
      subst tr
      rw [result] at effect
      simp only [journal,result]
      exact effect success
    | next t =>
      rw [result] at progress effect
      simp only [run,result] at done
      obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp done
      simp only [journal,result,copyRun]
      exact ih effect progress.1 rest success

-- Prepaid public CALL. Both accounts exist and have distinct addresses.
-- The surrounding transaction has already bought gas and set the nonce.
def send (sender target balance previous value : Nat) : Work :=
  .pair (.edit (.balance sender (balance-value))) (.edit (.balance target (previous+value)))

def received (base : Account) (value : Nat) := {base with balance := base.balance + value}

theorem receiveMirror {sender : Nat} {payer : Account} {w : World} (different : sender ≠ a)
    (funded : (view r).objects sender = some payer) (sync : Mirror p a base w (view r))
    (value : Nat) :
    Mirror p a (received base value) w
      (view (copyRun (save r) (send sender a payer.balance base.balance value))) := by
  have old := sync.storage
  unfold view at funded old
  simp only [send,view,copyRun,save,applyEdit,change,accountEdit,funded,Option.map_some,record,
    Rollback.View.set,put,if_neg (Ne.symm different),old]
  exact ⟨by simp [put,contract,received],sync.warm,sync.transit,sync.counter,sync.logs,sync.size,sync.addresses⟩

-- The passive opcode journal ends after the last address probe.
-- A release then performs a debit and a StateDB add (possibly create
-- or touch) in this same snapshot. Its input is the post-debit view.
def frameBody (p : Program) (a sender : Nat) (base payer : Account) (gas fuel : Nat) (tr : Trace)
    (r : Reference) :=
  let prior := Work.pair (send sender a payer.balance base.balance p.value)
    (journal p a fuel (start p gas))
  Work.pair prior (distribute p.context a (base.balance+p.value) tr.halt.why (copyRun (save r) prior))

def frameWork (p : Program) (a sender : Nat) (base payer : Account) (gas fuel : Nat) (tr : Trace)
    (r : Reference) :=
  Work.scope (!tr.halt.why.success) (frameBody p a sender base payer gas fuel tr r)

structure Readback (p : Program) (a : Nat) (base : Account) (r : Reference)
    (tr : Trace) (after : Database) : Prop where
  recipient : ∃ obj, after.journal.ledger.view.objects a = some obj ∧
    obj.balance = (if tr.halt.why.success then
      (closing a (received base p.value) tr.halt.why).balance else base.balance) ∧
    ∀ key, obj.storage key = finalSlot p tr.halt key
  refund : after.journal.ledger.view.refund = (usage tr.halt).counter
  revert : tr.halt.why.success = false →
    after.journal = r.current ∧ after.validRevisions = (project r).validRevisions
  success : tr.halt.why.success →
    Mirror p a (closing a (received base p.value) tr.halt.why) tr.halt.world after.journal.ledger.view
  logs : after.journal.ledger.view.logs p.context.transaction = logRefs p (retained tr.halt).length
  size : after.journal.ledger.view.logSize = p.context.firstLog+(retained tr.halt).length

theorem readLogs {after : Database} (held : Readback p a base r tr after) :
    (after.journal.ledger.view.logs p.context.transaction).map (resolve p tr.halt) =
      (receiptLogs p tr.halt).map some ∧
    after.journal.ledger.view.logSize = p.context.firstLog+(receiptLogs p tr.halt).length := by
  rw [held.logs,held.size,(publishedPayloads p tr.halt).2]
  exact ⟨resolveLogs _ _,rfl⟩

theorem journalResult {gas sender : Nat} {payer : Account}
    (width : p.code.length+32 < 2^63) (profile : supported p) (small : gas < 2^63)
    (valid : Rollback.Valid r) (different : sender ≠ a) (funded : (view r).objects sender = some payer)
    (sync : Mirror p a base (start p gas).world (view r)) (done : run p fuel (start p gas) = some tr) :
    ∃ after, VMCalls.execute (project r) (frameWork p a sender base payer gas fuel tr r) = some after ∧
      Readback p a base r tr after := by
  let body := frameBody p a sender base payer gas fuel tr r
  cases success : tr.halt.why.success with
  | false =>
    obtain ⟨after,ran,same,old,_⟩ := VMCalls.restoreParent r valid body
    refine ⟨after,by simp only [frameWork,success,Bool.not_false]; exact ran,
      ⟨⟨contract p base (start p gas).world,?_,?_,?_⟩,?_,fun _ => ⟨same,old⟩,(fun h => by simp [success] at h),?_,?_⟩⟩
    · rw [same]; exact sync.storage
    · simp [contract,success]
    · intro k
      rw [finalSlot,if_neg (by simp [success])]
      rfl
    · rw [same]
      simp only [usage,success,Bool.false_eq_true,↓reduceIte]
      exact sync.counter
    · rw [same,retained,if_neg (by simp [success])]
      exact sync.logs
    · rw [same,retained,if_neg (by simp [success])]
      exact sync.size
  | true =>
    have before := receiveMirror different funded sync p.value
    have prior := mirrorRun width ((supportExact p).mp profile) before (beginFrame p gas small) done success
    have after := mirrorDelivery (why := tr.halt.why) prior
    have finished := nestedScopes r valid (.scope false body)
    refine ⟨_,by simp only [frameWork,success,Bool.not_true]; exact finished.run,
      ⟨⟨contract p (closing a (received base p.value) tr.halt.why) tr.halt.world,after.storage,?_,?_⟩,?_,
        fun h => by simp [success] at h,(fun _ => after),?_,?_⟩⟩
    · simp only [contract,success,↓reduceIte]
    · intro k
      rw [finalSlot,if_pos success]
      rfl
    · simp only [usage,success,↓reduceIte]
      exact after.counter
    · rw [retained,if_pos success]
      exact after.logs
    · rw [retained,if_pos success]
      exact after.size

-- Link the actual purchased gas, frame trace, per-opcode journal and
-- receipt. The initial view models the post-purchase, post-nonce state.
theorem accountJournal {sender scheme fee balance pool before limit : Nat}
    {payer : Account} {access : List Intrinsic.Access} {o : GasFees.Offer}
    (width : p.code.length+32 < 2^63) (profile : supported p)
    (room : Intrinsic.payload (Intrinsic.measure p.data access) ≤ Intrinsic.accountLimit)
    (amount : Intrinsic.extra .account scheme = some fee)
    (admission : GasFees.gate o balance pool = .ok) (value : o.value = p.value)
    (ready : initialCost p access fee ≤ o.limit)
    (block : before + pool = limit) (bounded : limit < 2^63)
    (valid : Rollback.Valid r) (different : sender ≠ a)
    (funded : (view r).objects sender = some payer) (purchased : payer.balance = balance - GasFees.prepay o)
    (space : base.balance + p.value < 2^256)
    (sync : Mirror p a base {warm := prewarmed a access, addresses := p.prepared} (view r))
    (warmth : p.warm = prewarmed a access) :
    let entry := accountEntry p access fee o balance pool
    let gas := entry.purchase.left
    entry.verdict = .ready ∧ gas + initialCost p access fee = o.limit ∧ p.value ≤ payer.balance ∧
    ∃ tr qs after, run p (gas+1) (start p gas) = some tr ∧ Result p gas (start p gas) tr ∧
      VMCalls.execute (project r) (frameWork p a sender base payer gas (gas+1) tr r) = some after ∧
      Readback p a base r tr after ∧ base.balance + transfer p tr.halt < 2^256 ∧
      Settled p o gas (initialCost p access fee) before pool balance limit tr qs ∧
      (receipt o before tr.halt).gas +
        min after.journal.ledger.view.refund ((initialCost p access fee + qs.sum)/5) =
        initialCost p access fee + qs.sum := by
  obtain ⟨entry,gas,tr,qs,done,result,charges,_⟩ :=
    accountRun width profile room amount admission value ready block bounded
  have available := GasFees.accepted.mp admission
  have money := (GasFees.prepaidWithRoom available).1
  have fits := available.gasRoom
  rw [← warmth] at sync
  obtain ⟨after,applied,same⟩ := journalResult width profile (by omega) valid different funded sync done
  refine ⟨entry,gas,by omega,tr,qs,after,done,result,applied,same,?_,charges,?_⟩
  · unfold transfer
    split <;> omega
  · rw [same.refund,← charges.cap]
    exact charges.gasUsed

-- Construct rather than assume all transaction-specific fields. The
-- rest of the block context is supplied by the caller's header view.
def publicFrame (p : Program) (o : GasFees.Offer) (sender address balance limit : Nat)
    (access : List Intrinsic.Access) : Program :=
  let c := {p.context with sender, address, balance, gasLimit := limit, gasPrice := GasFees.price o, baseFee := o.base}
  {p with value := o.value, warm := prewarmed address access, context := c,
          prepared := preparedAddresses p.context sender address access}

theorem entryFields (p : Program) (o : GasFees.Offer) (sender address balance limit : Nat)
    (access : List Intrinsic.Access) (i : Nat) :
    let q := publicFrame p o sender address balance limit access
    sourceWord q i .origin = sender ∧ sourceWord q i .caller = sender ∧
    sourceWord q i .address = address ∧ sourceWord q i .gasPrice = GasFees.price o ∧
    sourceWord q i .selfBalance = balance + o.value ∧ sourceWord q i .gasLimit = limit ∧
    sourceWord q i .baseFee = o.base ∧ sourceWord q i .coinbase = p.context.coinbase ∧
    sourceWord q i .timestamp = p.context.timestamp ∧ sourceWord q i .number = p.context.number ∧
    sourceWord q i .difficulty = p.context.difficulty ∧ sourceWord q i .chainID = p.context.chainID ∧
    sourceWord q i .returnSize = 0 ∧ sourceWord q i .blockHash = previous p.context i := by
  simp [sourceWord,publicFrame,previous]

theorem frameReadback {sender scheme fee balance pool before limit : Nat}
    {payer : Account} {access : List Intrinsic.Access} {o : GasFees.Offer}
    (width : p.code.length+32 < 2^63) (profile : supported p)
    (room : Intrinsic.payload (Intrinsic.measure p.data access) ≤ Intrinsic.accountLimit)
    (amount : Intrinsic.extra .account scheme = some fee)
    (admission : GasFees.gate o balance pool = .ok)
    (ready : initialCost p access fee ≤ o.limit)
    (block : before + pool = limit) (bounded : limit < 2^63)
    (valid : Rollback.Valid r) (different : sender ≠ a)
    (funded : (view r).objects sender = some payer) (purchased : payer.balance = balance - GasFees.prepay o)
    (space : base.balance + o.value < 2^256)
    (sync : Mirror p a base
      {warm := prewarmed a access, addresses := preparedAddresses p.context sender a access} (view r)) :
    let q := publicFrame p o sender a base.balance limit access
    let gas := (accountEntry q access fee o balance pool).purchase.left
    ∃ tr qs after obj, run q (gas+1) (start q gas) = some tr ∧
      VMCalls.execute (project r) (frameWork q a sender base payer gas (gas+1) tr r) = some after ∧
      Readback q a base r tr after ∧ Settled q o gas (initialCost q access fee) before pool balance limit tr qs ∧
      after.journal.ledger.view.objects a = some obj ∧
      obj.balance = (if tr.halt.why.success then
        routed a (sourceWord q 0 .selfBalance) tr.halt.why a (sourceWord q 0 .selfBalance)
        else base.balance) := by
  let q := publicFrame p o sender a base.balance limit access
  have startState : Mirror q a base {warm := prewarmed a access, addresses := q.prepared} (view r) :=
    ⟨sync.storage,sync.warm,sync.transit,sync.counter,sync.logs,sync.size,sync.addresses⟩
  obtain ⟨_,_,_,tr,qs,after,done,_,applied,visible,_,account,_⟩ :=
    accountJournal (p := q) width profile room amount admission rfl ready block bounded
      valid different funded purchased space startState rfl
  obtain ⟨obj,read,same,_⟩ := visible.recipient
  refine ⟨tr,qs,after,obj,done,applied,visible,account,read,?_⟩
  exact same

theorem accessReadback {gas : Nat} {after : Database}
    (sync : Mirror p a base (start p gas).world (view r))
    (result : Readback p a base r tr after) (address : Nat) :
    after.journal.ledger.view.warm address =
      decide (address ∈ if tr.halt.why.success then tr.halt.world.addresses else p.prepared) := by
  cases done : tr.halt.why.success with
  | false =>
    rw [(result.revert done).1]
    exact sync.addresses address
  | true => exact (result.success done).addresses address

-- Track the account columns read by BALANCE and EXTCODEHASH in the
-- snapshot model. Code identities use the same supplied equality labels.
def Peer.fields (peer : Peer) := (peer.balance,peer.nonce,peer.label)

def columns (c : Context) (v : Rollback.View) (address : Nat) :=
  let obj := (v.objects address).getD {}
  (obj.balance,obj.nonce,codeLabel c obj.code)

def finalColumns (a amount : Nat) (why : Reason) (k : Nat) (prior : Nat × Nat × Nat) :=
  (routed a amount why k prior.1,prior.2)

theorem deliveredColumns (c : Context) (a amount : Nat) (why : Reason) (v : Rollback.View) (k : Nat) :
    columns c (delivered a amount why v) k =
      finalColumns a amount why k (columns c v k) := by
  cases why with
  | released b =>
    by_cases zero : amount = 0 <;> by_cases same : k = a <;> by_cases hit : k = b
    all_goals
      first | subst b | skip
      first | subst a | skip
      simp [columns,finalColumns,codeLabel,routed,delivered,debited,Rollback.View.modify,Rollback.View.set,
        put,creditObject, *]
    all_goals cases v.objects k <;> simp
  | _ => rfl

def passive : Work → Bool
  | .skip => true
  | .pair one two => passive one && passive two
  | .scope _ body => passive body
  | .edit (.storage ..) | .edit (.transient ..) | .edit (.address ..)
  | .edit (.slot ..) | .edit (.log ..) | .edit (.refund ..) => true
  | _ => false

theorem passiveEdit (c : Context) (r : Reference) (x : Rollback.Edit) (ok : passive (.edit x)) :
    columns c (view (copyRun r (.edit x))) = columns c (view r) := by
  cases x with
  | storage address key value =>
    funext k
    by_cases unchanged : ((r.current.ledger.view.objects address).getD {}).storage key = value
    · simp only [copyRun,view,applyEdit,change,if_pos unchanged]
    · simp only [copyRun,view,applyEdit,change,if_neg unchanged]
      cases old : r.current.ledger.view.objects address with
      | none => simp [accountEdit,old]
      | some obj =>
        by_cases same : k = address <;>
          simp [accountEdit,old,record,columns,Rollback.View.set,put,same]
  | address a =>
    by_cases old : r.current.ledger.view.warm a = true <;>
      simp only [copyRun,view,applyEdit,change,old,↓reduceIte] <;> rfl
  | slot a k =>
    by_cases old : r.current.ledger.view.slots (a,k) = true <;>
      simp only [copyRun,view,applyEdit,change,old,↓reduceIte] <;> rfl
  | transient a k v =>
    by_cases old : r.current.ledger.view.transient (a,k) = v <;>
      simp only [copyRun,view,applyEdit,change,old,↓reduceIte] <;> rfl
  | log | refund => rfl
  | _ => contradiction

theorem passiveRun (c : Context) (r : Reference) (body : Work) (ok : passive body) :
    columns c (view (copyRun r body)) = columns c (view r) := by
  induction body generalizing r with
  | skip => rfl
  | edit x => exact passiveEdit c r x ok
  | pair one two a b =>
    obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp ok
    exact (b _ t).trans (a r l)
  | scope failed body ih =>
    cases failed
    · exact ih (save r) ok
    · rfl

theorem passiveInvoke (p : Program) (s : Machine) (k : VMCalls.Kind) :
    passive (invokeEdits p s k) := by
  simp only [invokeEdits]
  split
  · cases route p (callSite p s k) <;> rfl
  · split <;> rfl

theorem passiveActions (p : Program) (a : Nat) (s : Machine) : passive (actions p a s) := by
  unfold actions
  split
  · cases decode (opcode p s) with
    | invoke k => exact passiveInvoke p s k
    | release | inspect => simp only [edits]; split <;> rfl
    | sized => simp only [edits]; split <;> split <;> rfl
    | plain op _ => cases op <;> try rfl
                    simp only [edits]; split <;> rfl
    | store =>
      have counter (n k : Nat) : passive (VMCalls.counterEdit n k) := by
        unfold VMCalls.counterEdit; split <;> rfl
      simp only [edits,VMCalls.storeWork]
      split
      · rfl
      · split <;> simp [passive,VMCalls.tentative,VMCalls.chargeEdits,counter]
    | _ => rfl
  · rfl

theorem journalColumns (p : Program) (a fuel : Nat) (s : Machine) (r : Reference) :
    columns p.context (view (copyRun r (journal p a fuel s))) = columns p.context (view r) := by
  apply passiveRun
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [journal]
    split
    · simp [passive,passiveActions,ih]
    · exact passiveActions _ _ _

def Consistent (p : Program) (v : Rollback.View) :=
  ∀ k, columns p.context v k = (lookupPeer p k).fields

theorem enteredColumns {payer : Account} {gas : Nat}
    (different : p.context.sender ≠ p.context.address)
    (funded : (view r).objects p.context.sender = some payer)
    (sync : Mirror p p.context.address base (start p gas).world (view r))
    (balance : p.context.balance = base.balance) (aligned : Consistent p (view r)) (k : Nat) :
    let transferEdits := send p.context.sender p.context.address payer.balance base.balance p.value
    columns p.context (view (copyRun (save r) transferEdits)) k = (visible p k).fields := by
  have old := sync.storage
  have source := aligned p.context.sender
  have target := aligned p.context.address
  have atK := aligned k
  simp [columns,Peer.fields,funded] at source
  simp [columns,Peer.fields,old,contract] at target
  unfold view at funded old atK
  simp only [send,view,copyRun,save,applyEdit,change,accountEdit,funded,Option.map_some,record,
    Rollback.View.set,put,if_neg (Ne.symm different),old]
  by_cases dst : k = p.context.address
  · subst k
    simp [columns,Peer.fields,visible,contract,balance,target,put]
  by_cases src : k = p.context.sender
  · subst k
    simp [columns,Peer.fields,visible,different,source,put]
  · simpa [columns,visible,dst,src,put] using atK

-- The same balances, nonces and code identities are available before
-- every instruction (any fuel prefix). A successful release routes
-- the balance after the last lookup. Other successful exits keep all
-- columns. Failure restores the view observed before the transfer.
theorem frameColumns {payer : Account} {gas : Nat} {after : Database}
    (valid : Rollback.Valid r) (different : p.context.sender ≠ p.context.address)
    (funded : (view r).objects p.context.sender = some payer)
    (sync : Mirror p p.context.address base (start p gas).world (view r))
    (balance : p.context.balance = base.balance) (aligned : Consistent p (view r))
    (ran : VMCalls.execute (project r)
      (frameWork p p.context.address p.context.sender base payer gas fuel tr r) = some after)
    (k : Nat) :
    let paid := copyRun (save r)
      (send p.context.sender p.context.address payer.balance base.balance p.value)
    (∀ n, columns p.context (view (copyRun paid (journal p p.context.address n (start p gas)))) k =
       (visible p k).fields) ∧
    columns p.context after.journal.ledger.view k =
      if tr.halt.why.success then finalColumns p.context.address (base.balance+p.value)
        tr.halt.why k (visible p k).fields else (lookupPeer p k).fields := by
  have entry := enteredColumns different funded sync balance aligned k
  have prefixRead (n : Nat) := (congrFun (journalColumns p p.context.address n (start p gas)
    (copyRun (save r) (send p.context.sender p.context.address payer.balance base.balance p.value))) k).trans entry
  refine ⟨prefixRead,?_⟩
  rw [(nestedScopes r valid _).run] at ran
  obtain rfl := Option.some.inj ran
  cases done : tr.halt.why.success with
  | false => simp only [frameWork,copyRun,done,Bool.not_false,Bool.false_eq_true,↓reduceIte]; exact aligned k
  | true =>
    simp only [frameWork,copyRun,done,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    let prior := copyRun (copyRun (save r)
      (send p.context.sender p.context.address payer.balance base.balance p.value))
      (journal p p.context.address fuel (start p gas))
    change columns p.context (view (copyRun prior (distribute p.context p.context.address
      (base.balance+p.value) tr.halt.why prior))) k = _
    rw [distribution,deliveredColumns]
    exact congrArg (finalColumns _ _ _ _) (prefixRead fuel)

-- Account for each address separately, so aliases of the sender,
-- beneficiary and block fee recipient receive every applicable posting.
def share (k address amount : Nat) := if k = address then amount else 0

def releasedAmount (p : Program) : Reason → Nat
  | .released _ => p.context.balance+p.value
  | _ => 0

def releaseShare (p : Program) (k : Nat) : Reason → Nat
  | .released b => share k b (p.context.balance+p.value)
  | _ => 0

def CreditRoom (p : Program) (why : Reason) :=
  ∀ b, why = .released b →
    (if b = p.context.address then 0 else (visible p b).balance) +
      (p.context.balance+p.value) < modulus

theorem routedAmount (p : Program) (k : Nat) (why : Reason) (room : CreditRoom p why) :
    routed p.context.address (p.context.balance+p.value) why k (visible p k).balance +
        share k p.context.address (releasedAmount p why) =
      (visible p k).balance + releaseShare p k why := by
  cases why with
  | released b =>
    have fits := room b rfl
    by_cases self : k = p.context.address
    · subst k
      by_cases same : b = p.context.address
      · subst b
        simp only [↓reduceIte,Nat.zero_add] at fits
        simp [share,releasedAmount,releaseShare,visible,balanceKept _ _ _ fits]
      · simp [share,releasedAmount,releaseShare,visible,routed,Ne.symm same]
    by_cases dest : k = b
    · subst k
      rw [if_neg self] at fits
      simp [share,releaseShare,routed,self,Nat.mod_eq_of_lt fits]
    · simp [share,releaseShare,routed,self,dest]
  | _ => simp [routed,share,releasedAmount,releaseShare]

theorem enteredAmount (p : Program) (k : Nat) (different : p.context.sender ≠ p.context.address)
    (money : p.value ≤ (lookupPeer p p.context.sender).balance) :
    (visible p k).balance + share k p.context.sender p.value =
      (if k = p.context.address then p.context.balance else (lookupPeer p k).balance) +
      share k p.context.address p.value := by
  by_cases target : k = p.context.address
  · simp [visible,target,share,Ne.symm different]
  by_cases sender : k = p.context.sender
  · simp [visible,share,sender,different,Nat.sub_add_cancel money]
  · simp [visible,share,sender,target]

def moneyAt (p : Program) (o : GasFees.Offer) (h : Halt) (v : Rollback.View) (k : Nat) :=
  (columns p.context v k).1 + share k p.context.sender (GasFees.returnValue o (usage h)) +
    share k p.context.coinbase (GasFees.reward o (usage h))

theorem addressSettlement {payer : Account} {gas : Nat} {after : Database}
    {o : GasFees.Offer} {intrinsic before pool balance limit : Nat} {qs : List Nat}
    (valid : Rollback.Valid r) (different : p.context.sender ≠ p.context.address)
    (funded : (view r).objects p.context.sender = some payer)
    (sync : Mirror p p.context.address base (start p gas).world (view r))
    (prior : p.context.balance = base.balance) (aligned : Consistent p (view r))
    (money : p.value ≤ (lookupPeer p p.context.sender).balance)
    (room : CreditRoom p tr.halt.why)
    (ran : VMCalls.execute (project r)
      (frameWork p p.context.address p.context.sender base payer gas fuel tr r) = some after)
    (fees : Settled p o gas intrinsic before pool balance limit tr qs) (k : Nat) :
    let fee := GasFees.reward o (usage tr.halt)
    let retained := transfer p tr.halt
    let c := p.context
    moneyAt p o tr.halt after.journal.ledger.view k +
      share k c.sender (retained + fee + GasFees.burned o (usage tr.halt)) +
      share k c.address (releasedAmount p tr.halt.why) =
    (columns c (view r) k).1 + share k c.sender (GasFees.prepay o) +
      share k c.address retained + releaseShare p k tr.halt.why + share k c.coinbase fee := by
  have atTarget : (lookupPeer p p.context.address).balance = p.context.balance := by
    have initial := aligned p.context.address
    simp only [columns,Peer.fields,sync.storage,contract,Option.getD_some,Prod.mk.injEq] at initial
    exact initial.1.symm.trans prior.symm
  have entered := enteredAmount p k different money
  have equal : (if k = p.context.address then p.context.balance else (lookupPeer p k).balance) =
      (lookupPeer p k).balance := by
    split
    · next h => rw [h,atTarget]
    · rfl
  rw [equal] at entered
  have routedFunds := routedAmount p k tr.halt.why room
  have post := (frameColumns valid different funded sync prior aligned ran k).2
  have paid := fees.fee
  simp only [moneyAt,post,aligned k,← prior]
  cases status : tr.halt.why.success with
  | true =>
    simp only [status,transfer,↓reduceIte,finalColumns,Peer.fields]
    unfold share at entered routedFunds ⊢
    by_cases sender : k = p.context.sender
    · simp only [sender,↓reduceIte] at entered routedFunds ⊢
      omega
    · simp only [if_neg sender] at entered ⊢
      omega
  | false =>
    have empty : releasedAmount p tr.halt.why = 0 ∧ releaseShare p k tr.halt.why = 0 := by
      cases reason : tr.halt.why <;> first | exact ⟨rfl,rfl⟩ | rw [reason] at status; contradiction
    simp only [status,transfer,Bool.false_eq_true,↓reduceIte,empty.1,empty.2,Peer.fields]
    unfold share
    split <;> omega

end Ghost.VMFlow

#print axioms Ghost.VMFlow.mirrorRun
#print axioms Ghost.VMFlow.receiveMirror
#print axioms Ghost.VMFlow.readLogs
#print axioms Ghost.VMFlow.journalResult
#print axioms Ghost.VMFlow.accountJournal
#print axioms Ghost.VMFlow.entryFields
#print axioms Ghost.VMFlow.frameReadback
#print axioms Ghost.VMFlow.accessReadback
#print axioms Ghost.VMFlow.deliveredColumns
#print axioms Ghost.VMFlow.passiveEdit
#print axioms Ghost.VMFlow.passiveRun
#print axioms Ghost.VMFlow.passiveInvoke
#print axioms Ghost.VMFlow.passiveActions
#print axioms Ghost.VMFlow.journalColumns
#print axioms Ghost.VMFlow.enteredColumns
#print axioms Ghost.VMFlow.frameColumns
#print axioms Ghost.VMFlow.routedAmount
#print axioms Ghost.VMFlow.enteredAmount
#print axioms Ghost.VMFlow.addressSettlement
