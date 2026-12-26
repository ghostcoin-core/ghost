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
  exact ⟨by simp [put,contract,received],sync.warm,sync.transit,sync.counter⟩

def frameWork (p : Program) (a sender : Nat) (base payer : Account) (gas fuel : Nat) (tr : Trace) :=
  Work.scope (!tr.halt.why.success)
    (.pair (send sender a payer.balance base.balance p.value)
      (journal p a fuel (start p gas)))

structure Readback (p : Program) (a : Nat) (base : Account) (r : Reference)
    (tr : Trace) (after : Database) : Prop where
  recipient : ∃ obj, after.journal.ledger.view.objects a = some obj ∧
    obj.balance = base.balance + transfer p tr.halt ∧
    ∀ key, obj.storage key = finalSlot p tr.halt key
  refund : after.journal.ledger.view.refund = (usage tr.halt).counter
  revert : tr.halt.why.success = false →
    after.journal = r.current ∧ after.validRevisions = (project r).validRevisions
  success : tr.halt.why.success →
    Mirror p a (received base p.value) tr.halt.world after.journal.ledger.view

theorem journalResult {gas sender : Nat} {payer : Account}
    (width : p.code.length+32 < 2^63) (profile : supported p) (small : gas < 2^63)
    (valid : Rollback.Valid r) (different : sender ≠ a) (funded : (view r).objects sender = some payer)
    (sync : Mirror p a base (start p gas).world (view r)) (done : run p fuel (start p gas) = some tr) :
    ∃ after, VMCalls.execute (project r) (frameWork p a sender base payer gas fuel tr) = some after ∧
      Readback p a base r tr after := by
  let body := Work.pair (send sender a payer.balance base.balance p.value)
    (journal p a fuel (start p gas))
  cases success : tr.halt.why.success with
  | false =>
    obtain ⟨after,ran,same,old,_⟩ := VMCalls.restoreParent r valid body
    refine ⟨after,by simp only [frameWork,success,Bool.not_false]; exact ran,
      ⟨⟨contract p base (start p gas).world,?_,?_,?_⟩,?_,fun _ => ⟨same,old⟩,fun h => by simp [success] at h⟩⟩
    · rw [same]; exact sync.storage
    · simp [contract,transfer,success]
    · intro k
      rw [finalSlot,if_neg (by simp [success])]
      rfl
    · rw [same]
      simp only [usage,success,Bool.false_eq_true,↓reduceIte]
      exact sync.counter
  | true =>
    have before := receiveMirror different funded sync p.value
    have after := mirrorRun width ((supportExact p).mp profile) before (beginFrame p gas small) done success
    have finished := nestedScopes r valid (.scope false body)
    refine ⟨_,by simp only [frameWork,success,Bool.not_true]; exact finished.run,
      ⟨⟨contract p (received base p.value) tr.halt.world,after.storage,?_,?_⟩,?_,
        fun h => by simp [success] at h,fun _ => after⟩⟩
    · simp [contract,received,transfer,success]
    · intro k
      rw [finalSlot,if_pos success]
      rfl
    · simp only [usage,success,↓reduceIte]
      exact after.counter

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
    (sync : Mirror p a base {warm := prewarmed a access} (view r))
    (warmth : p.warm = prewarmed a access) :
    let entry := accountEntry p access fee o balance pool
    let gas := entry.purchase.left
    entry.verdict = .ready ∧ gas + initialCost p access fee = o.limit ∧ p.value ≤ payer.balance ∧
    ∃ tr qs after, run p (gas+1) (start p gas) = some tr ∧ Result p gas (start p gas) tr ∧
      VMCalls.execute (project r) (frameWork p a sender base payer gas (gas+1) tr) = some after ∧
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

end Ghost.VMFlow

#print axioms Ghost.VMFlow.mirrorRun
#print axioms Ghost.VMFlow.receiveMirror
#print axioms Ghost.VMFlow.journalResult
#print axioms Ghost.VMFlow.accountJournal
