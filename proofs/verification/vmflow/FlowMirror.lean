import FlowAccount

namespace Ghost.VMFlow

open Ghost.Rollback (Account View Reference record change put applyEdit accountEdit)
open Ghost.VMCalls (copyRun ReferenceCounter StoreCharge counterEdit chargeEdits)

-- The contract already exists. Its balance/nonce/code are fixed by the
-- call-entry transfer, before the first opcode. Only its storage changes.
def contract (p : Program) (base : Account) (w : World) :=
  {base with storage := readSlot p w.slots}

structure Mirror (p : Program) (a : Nat) (base : Account) (w : World) (v : View) : Prop where
  storage : v.objects a = some (contract p base w)
  warm : ∀ key, v.slots (a,key) = decide (key ∈ w.warm)
  transit : ∀ key, v.transient (a,key) = lookup key w.transient
  counter : v.refund = w.counter
  logs : v.logs p.context.transaction = logRefs p w.logs.length
  size : v.logSize = p.context.firstLog+w.logs.length
  addresses : ∀ address, v.warm address = decide (address ∈ w.addresses)

variable {p : Program} {a : Nat} {base : Account} {w : World} {r : Reference}

def view (r : Reference) := r.current.ledger.view

theorem storeView (p : Program) (xs : List Slot) (key value : Nat) :
    readSlot p ((focus p key xs).write key value) = put (readSlot p xs) key value := by
  funext other
  by_cases same : key = other
  · subst other
    have hit := writeSame p xs key value
    exact congrArg VMCalls.Cell.current hit |>.trans (by simp [put,VMCalls.Cell.write])
  · simp [writeOther p xs key value other same,put,Ne.symm same]

theorem mirrorStore (sync : Mirror p a base w (view r)) (key value : Nat) :
    Mirror p a base {w with slots := (focus p key w.slots).write key value}
      (view (copyRun r (.edit (.storage a key value)))) := by
  have old := sync.storage
  unfold view at old
  by_cases same : readSlot p w.slots key = value
  · have eq : put (readSlot p w.slots) key value = readSlot p w.slots := by
      funext k
      by_cases matchKey : k = key <;> simp [put,matchKey,same]
    simp only [copyRun,view,applyEdit,change,old,Option.getD_some,contract,same,↓reduceIte]
    exact ⟨by simp [old,contract,storeView,eq],sync.warm,sync.transit,sync.counter,sync.logs,sync.size,sync.addresses⟩
  · simp only [copyRun,view,applyEdit,change,old,Option.getD_some,contract,if_neg same,
      accountEdit,Option.map_some,record,View.set]
    exact ⟨by simp [put,contract,storeView],sync.warm,sync.transit,sync.counter,sync.logs,sync.size,sync.addresses⟩

theorem mirrorWarm (sync : Mirror p a base w (view r)) (key : Nat) :
    Mirror p a base (warm w key) (view (copyRun r (.edit (.slot a key)))) := by
  by_cases present : (view r).slots (a,key) = true
  · have hit := of_decide_eq_true ((sync.warm key).symm.trans present)
    unfold view at present
    simp only [copyRun,view,applyEdit,change,present,↓reduceIte]
    refine ⟨sync.storage,?_,sync.transit,sync.counter,sync.logs,sync.size,sync.addresses⟩
    intro k
    change (view r).slots (a,k) = _
    rw [sync.warm]
    by_cases equal : k = key <;> simp [warm,equal,hit]
  · unfold view at present
    simp only [copyRun,view,applyEdit,change,if_neg present,record]
    refine ⟨sync.storage,?_,sync.transit,sync.counter,sync.logs,sync.size,sync.addresses⟩
    intro k
    change put (view r).slots (a,key) true (a,k) = _
    by_cases equal : k = key <;> simp [put,warm,equal,sync.warm]

theorem mirrorTransient (sync : Mirror p a base w (view r)) (key value : Nat) :
    Mirror p a base {w with transient := (key,value)::w.transient}
      (view (copyRun r (.edit (.transient a key value)))) := by
  have lookupNew (k : Nat) : lookup k ((key,value)::w.transient) =
      if k = key then value else lookup k w.transient := by
    by_cases same : k = key
    · simp [lookup,List.lookup,same]
    · have ne : (k == key) = false := Bool.eq_false_iff.mpr (fun h => same (eq_of_beq h))
      simp [lookup,List.lookup,same,ne]
  by_cases same : (view r).transient (a,key) = value
  · have unchanged := (sync.transit key).symm.trans same
    unfold view at same
    simp only [copyRun,view,applyEdit,change,same,↓reduceIte]
    refine ⟨sync.storage,sync.warm,?_,sync.counter,sync.logs,sync.size,sync.addresses⟩
    intro k
    change (view r).transient (a,k) = _
    rw [sync.transit,lookupNew]
    split <;> simp_all
  · unfold view at same
    simp only [copyRun,view,applyEdit,change,if_neg same,record]
    refine ⟨sync.storage,sync.warm,?_,sync.counter,sync.logs,sync.size,sync.addresses⟩
    intro k
    change put (view r).transient (a,key) value (a,k) = _
    simp [put,lookupNew,sync.transit]

theorem counterEditOnly (r : Reference) (delta n : Nat) :
    let after := view (copyRun r (counterEdit delta n))
    after = {(view r) with refund := after.refund} := by
  unfold counterEdit
  split <;> rfl

theorem quoteOnly (r : Reference) (n : Nat) (q : StoreCharge) :
    let after := view (copyRun r (chargeEdits n q))
    after = {(view r) with refund := after.refund} := by
  let first := copyRun r (counterEdit q.remove (n-q.remove))
  let added := VMMemory.low (n-q.remove+q.add)
  let second := copyRun first (counterEdit q.add added)
  let last := copyRun second (counterEdit q.restore (VMMemory.low (added+q.restore)))
  have one : view first = {(view r) with refund := (view first).refund} := counterEditOnly _ _ _
  have two : view second = {(view first) with refund := (view second).refund} := counterEditOnly _ _ _
  have three : view last = {(view second) with refund := (view last).refund} := counterEditOnly _ _ _
  exact three.trans (by rw [two,one]; rfl)

theorem mirrorPrice (sync : Mirror p a base w (view r)) (width : w.counter < VMMemory.modulus)
    {q : StoreCharge} {n : Nat} (updated : q.update w.counter = some n) :
    Mirror p a base {w with counter := n} (view (copyRun r (chargeEdits w.counter q))) := by
  have count : ReferenceCounter r = w.counter := sync.counter
  have amount := VMCalls.chargeMatches r q (by rw [count]; exact width)
  rw [count] at amount
  have same : ReferenceCounter (copyRun r (chargeEdits w.counter q)) = n := by
    rw [amount]
    unfold StoreCharge.update at updated
    split at updated
    · contradiction
    exact Option.some.inj updated
  rw [quoteOnly]
  exact ⟨sync.storage,sync.warm,sync.transit,same,sync.logs,sync.size,sync.addresses⟩

theorem mirrorLog (sync : Mirror p a base w (view r)) (payload : Payload) :
    Mirror p a base {w with logs := w.logs ++ [payload]}
      (view (copyRun r (.edit (.log p.context.transaction w.logs.length)))) := by
  simp only [copyRun,view,applyEdit,change,record]
  refine ⟨sync.storage,sync.warm,sync.transit,sync.counter,?_,?_,sync.addresses⟩
  · let tx := p.context.transaction
    change put (view r).logs tx ((view r).logs tx ++ [((view r).logSize,w.logs.length)]) tx =
      logRefs p (w.logs ++ [payload]).length
    simp [put,tx,sync.logs,sync.size,logRefs,List.range_succ]
  · change (view r).logSize+1 = p.context.firstLog+(w.logs ++ [payload]).length
    simp [sync.size,Nat.add_assoc]

theorem mirrorAddress (sync : Mirror p a base w (view r)) (address : Nat) :
    Mirror p a base (mark w address) (view (copyRun r (.edit (.address address)))) := by
  by_cases present : (view r).warm address = true
  · have hit := of_decide_eq_true ((sync.addresses address).symm.trans present)
    unfold view at present
    simp only [copyRun,view,applyEdit,change,present,↓reduceIte]
    refine ⟨sync.storage,sync.warm,sync.transit,sync.counter,sync.logs,sync.size,?_⟩
    intro k
    change (view r).warm k = _
    rw [sync.addresses]
    by_cases equal : k = address <;> simp [mark,equal,hit]
  · unfold view at present
    simp only [copyRun,view,applyEdit,change,if_neg present,record]
    refine ⟨sync.storage,sync.warm,sync.transit,sync.counter,sync.logs,sync.size,?_⟩
    intro k
    change put (view r).warm address true k = _
    by_cases equal : k = address <;> simp [put,mark,equal,sync.addresses]

end Ghost.VMFlow

#print axioms Ghost.VMFlow.storeView
#print axioms Ghost.VMFlow.mirrorStore
#print axioms Ghost.VMFlow.mirrorWarm
#print axioms Ghost.VMFlow.mirrorTransient
#print axioms Ghost.VMFlow.counterEditOnly
#print axioms Ghost.VMFlow.quoteOnly
#print axioms Ghost.VMFlow.mirrorPrice
#print axioms Ghost.VMFlow.mirrorLog
#print axioms Ghost.VMFlow.mirrorAddress
