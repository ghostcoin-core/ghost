import FlowBytes

namespace Ghost.VMFlow

open Ghost.VMCalls (Cell CounterInvariant credits reserves)

def readSlot (p : Program) (slots : List Slot) (key : Nat) :=
  (focus p key slots).cell.current

theorem focusCons (p : Program) (key : Nat) (x : Slot) (xs : List Slot) :
    focus p key (x::xs) = if x.key = key then ⟨[],x.cell,xs⟩ else
      let rest := focus p key xs
      {rest with pre := x :: rest.pre} := by
  by_cases same : x.key = key
  · simp [focus,same]
  · simp [focus,same]
    split <;> rfl

theorem readCons (p : Program) (key : Nat) (x : Slot) (xs : List Slot) :
    readSlot p (x::xs) key = if x.key = key then x.cell.current else readSlot p xs key := by
  unfold readSlot
  rw [focusCons]
  split <;> rfl

-- Later writes find the same cell and retain its original column.
theorem writeSame (p : Program) (xs : List Slot) (key value : Nat) :
    let f := focus p key xs
    (focus p key (f.write key value)).cell = f.cell.write value := by
  induction xs with
  | nil => simp [Focus.write,focus]
  | cons x xs ih =>
    by_cases eq : x.key = key
    · simp [focusCons,eq,Focus.write]
    · simp only [focusCons,if_neg eq,Focus.write,List.cons_append]
      exact ih

theorem writeOther (p : Program) (xs : List Slot) (key value other : Nat) (different : key ≠ other) :
    readSlot p ((focus p key xs).write key value) other = readSlot p xs other := by
  induction xs with
  | nil =>
    change readSlot p [⟨key,_⟩] other = _
    rw [readCons,if_neg different]
  | cons x xs ih =>
    rw [readCons,focusCons]
    by_cases eq : x.key = key
    · simp [eq,Focus.write,readCons,different]
    · rw [if_neg eq]
      change readSlot p (x :: (focus p key xs).write key value) other = _
      rw [readCons,ih]

def cells (slots : List Slot) := slots.map Slot.cell

theorem replaceCell (f : Focus) (key v : Nat) :
    cells (f.write key v) = cells f.pre ++ f.cell.write v :: cells f.post := by
  simp [cells,Focus.write]

theorem appendClean (xs : List Cell) (value : Nat) :
    credits (xs ++ [⟨value,value⟩]) = credits xs ∧
      reserves (xs ++ [⟨value,value⟩]) = reserves xs := by
  simp [credits,reserves,Cell.pending,Cell.reserve]

variable {budget gas counter : Nat} {slots : List Slot}

-- The first visit to an untracked key extends the list by one clean
-- cell. All other visits keep the same list in its original order.
theorem focused (p : Program) (key : Nat)
    (ok : CounterInvariant budget gas counter (cells slots)) :
    let slot := focus p key slots
    CounterInvariant budget gas counter (cells slot.pre ++ slot.cell :: cells slot.post) := by
  have splitAt := @List.takeWhile_append_dropWhile Slot (fun x => x.key != key) slots
  unfold focus
  cases tail : slots.dropWhile (fun x => x.key != key) with
  | nil =>
    rw [tail,List.append_nil] at splitAt
    simp only [splitAt]
    have amount := appendClean (cells slots) (lookup key p.initial)
    obtain ⟨width,clears,paid⟩ := ok
    exact ⟨width,by rw [show cells [] = [] by rfl,amount.1]; exact clears,
      by rw [show cells [] = [] by rfl,amount.1,amount.2]; exact paid⟩
  | cons x xs =>
    rw [tail] at splitAt
    have shape := congrArg cells splitAt
    simp only [cells,List.map_append,List.map_cons] at shape
    simp only [cells,shape]
    exact ok

theorem storeCost (c : Cell) (value : Nat) (available : Bool) :
    100 ≤ (c.quote value available).cost := by
  simp only [Cell.quote,VMCalls.storeQuote,VMCalls.warmRead,VMCalls.cleanSet,
    VMCalls.cleanReset,VMCalls.coldLoad]
  repeat' first | omega | dsimp only | split

theorem addressMask (address high : Nat) (fits : address < 2^160) :
    lowAddress (address+high*2^160) = address := by
  simp [lowAddress,Nat.mod_eq_of_lt fits]

theorem addressCosts (w : World) (address : Nat) :
    addressPrice w address = (if address ∈ w.addresses then 100 else 2600) ∧
    addressPrice (mark w address) address = 100 ∧
    (∀ other, other ≠ address → addressPrice (mark w address) other = addressPrice w other) := by
  refine ⟨rfl,by simp [addressPrice,mark,warmPrice],?_⟩
  intro other different
  simp [addressPrice,mark,different]

theorem missingAccount (p : Program) (a : Nat) (noEntry : p.peers.lookup a = none)
    (target : a ≠ p.context.address) (payer : a ≠ p.context.sender) :
    queryValue p a .balance = 0 ∧ queryValue p a .size = 0 ∧ queryValue p a .hash = 0 ∧
    (visible p a).code = [] := by
  simp [queryValue,visible,lookupPeer,target,payer,noEntry,Peer.empty]

theorem emptyCodeAccount (p : Program) (a : Nat)
    (empty : (visible p a).label = p.context.emptyCode) (bytes : (visible p a).code = []) :
    queryValue p a .size = 0 ∧
    queryValue p a .hash = if (visible p a).nonce = 0 ∧ (visible p a).balance = 0
      then 0 else p.context.emptyCode := by
  simp [queryValue,bytes,empty,Peer.empty]

theorem selfQuery (p : Program) :
    queryValue p p.context.address .balance = sourceWord p 0 .selfBalance ∧
    queryValue p p.context.address .size = p.code.length ∧
    (visible p p.context.address).code = p.code := by
  simp [queryValue,visible,sourceWord]

theorem senderQuery (p : Program) (distinct : p.context.sender ≠ p.context.address) :
    queryValue p p.context.sender .balance =
      (lookupPeer p p.context.sender).balance-p.value := by
  simp [queryValue,visible,distinct]

section Calls
open Ghost.VMCalls (Site Kind Parent Child grant debit settleChild dispatch guardCall
  inputs inputAt outputAt snapshots rollback effect member parentGas regions finish)

theorem routeSafe (p : Program) (site : Site) (why : VMCalls.Fatal) :
    route p site ≠ .stop why := by
  have pass : guardCall site.kind (caller p) (target p site) site.args = none := by
    simp [guardCall,caller]
  simp only [route,dispatch,pass]
  repeat' first | split | simp

theorem callReturn (p : Program) (s : Machine) (site : Site) :
    settleChild (grant site) (childAt p s site) (route p site) =
      some (returned p s site) := by
  unfold returned
  cases path : route p site with
  | stop why => exact absurd path (routeSafe p site why)
  | _ => rfl

theorem callBound (p : Program) (s : Machine) (site : Site) :
    VMCalls.Bounded site (route p site) (childAt p s site) :=
  fun _ _ => Nat.min_le_right _ _

theorem childExact {p : Program} {s : Machine} {site : Site} {x : Child} {frame : Parent}
    (path : route p site = .entered frame)
    (supply : p.children[s.world.contacts.length]? = some x)
    (fit : x.left ≤ grant site) (failed : x.result = .exception → x.left = 0) :
    childAt p s site = x ∧ (contact p s site).child = x ∧
    (reply p s site).returnData = x.data ∧
    ((reply p s site).flag = 1 ↔ x.result = .success) := by
  have same : childAt p s site = x := by simp [childAt,supply,Nat.min_eq_left fit]
  refine ⟨same,?_⟩
  rcases x with ⟨result,left,data⟩
  cases result <;> simp [contact,reply,returned,settleChild,path,same,VMCalls.childResult,
    VMCalls.keepRevertGas,finish] at failed ⊢
  exact failed.symm

theorem callReady {p : Program} {s : Machine} {k : Kind} (ready : VMMemory.Ready s.mem)
    (small : s.gas < VMMemory.modulus) (backed : s.bytes.length = s.mem.bytes)
    (paid : (debit (callSite p s k)).status = .enter) :
    let site := callSite p s k
    let out := reply p s site
    VMMemory.Ready (debit site).mem ∧ out.memory.length = (debit site).mem.bytes ∧
    out.gas + callPrice p s k = s.gas ∧ out.gas + 100 ≤ s.gas ∧
    (contact p s site).input.length = site.args (inputAt k+1) := by
  let site := callSite p s k
  have funded : VMCalls.Funded site := ⟨ready,small,paid⟩
  obtain ⟨valid,larger,_⟩ := VMMemory.stepReady (member site.kind) funded.ready funded.width funded.charged
  have length : (expanded s site).length = (debit site).mem.bytes :=
    (VMMemory.resizedData s.bytes (debit site).mem.bytes).2.trans (Nat.max_eq_right (by rw [backed]; exact larger))
  have size := VMCalls.outputLength funded length (returned p s site)
  obtain ⟨_,net,less,_⟩ := parentGas funded (callBound p s site) (callReturn p s site) (expanded s site)
  refine ⟨valid,size.trans length,?_,less,VMCalls.inputLength funded length⟩
  rw [callPrice,← Nat.add_assoc]
  exact net

theorem callReply (p : Program) (s : Machine) (k : Kind) :
    let site := callSite p s k
    let out := reply p s site
    let ret := returned p s site
    out.returnData = ret.data ∧ (out.flag = 1 ↔ ret.result = some .success) ∧
      ((ret.result = none ∨ ret.result = some .exception) → out.memory = expanded s site) ∧
      ((ret.result = some .success ∨ ret.result = some .revert) →
        out.memory = VMCalls.copyOut (expanded s site) ret.data (VMMemory.low (site.args (outputAt k)))
          (VMMemory.low (site.args (outputAt k + 1)))) := by
  let site := callSite p s k
  obtain ⟨flag,_,buf,unchanged,copy⟩ := VMCalls.response site (expanded s site) (returned p s site)
  exact ⟨buf,flag,unchanged,copy⟩

end Calls

end Ghost.VMFlow

#print axioms Ghost.VMFlow.focusCons
#print axioms Ghost.VMFlow.readCons
#print axioms Ghost.VMFlow.writeSame
#print axioms Ghost.VMFlow.writeOther
#print axioms Ghost.VMFlow.replaceCell
#print axioms Ghost.VMFlow.appendClean
#print axioms Ghost.VMFlow.focused
#print axioms Ghost.VMFlow.storeCost
#print axioms Ghost.VMFlow.addressMask
#print axioms Ghost.VMFlow.addressCosts
#print axioms Ghost.VMFlow.missingAccount
#print axioms Ghost.VMFlow.emptyCodeAccount
#print axioms Ghost.VMFlow.selfQuery
#print axioms Ghost.VMFlow.senderQuery
#print axioms Ghost.VMFlow.routeSafe
#print axioms Ghost.VMFlow.callReturn
#print axioms Ghost.VMFlow.callBound
#print axioms Ghost.VMFlow.childExact
#print axioms Ghost.VMFlow.callReady
#print axioms Ghost.VMFlow.callReply
