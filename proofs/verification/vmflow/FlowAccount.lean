import FlowReceipt
import IntrinsicEntry

namespace Ghost.VMFlow

open Ghost.Intrinsic (Access measure payload extra byteCost tupleCost stage)
open Ghost.GasFees (Offer gate)

def prewarmed (address : Nat) (access : List Access) : List Nat :=
  access.flatMap fun a => if a.address = address then a.keys else []

def initialCost (p : Program) (access : List Access) (fee : Nat) :=
  21000 + (p.data.map byteCost).sum + (access.map tupleCost).sum + fee

def accountEntry (p : Program) (access : List Access) (fee : Nat)
    (o : Offer) (balance pool : Nat) :=
  stage .call (measure p.data access) fee o balance pool

theorem warmExact (address key : Nat) (access : List Access) :
    key ∈ prewarmed address access ↔ ∃ a ∈ access, a.address = address ∧ key ∈ a.keys := by
  simp only [prewarmed,List.mem_flatMap]
  apply exists_congr
  intro a
  by_cases same : a.address = address <;> simp [same]

variable {p : Program} {access : List Access} {scheme fee : Nat} {o : Offer}
  {before pool limit balance : Nat}

theorem accountReady (room : payload (measure p.data access) ≤ Intrinsic.accountLimit)
    (amount : extra .account scheme = some fee) (o : Offer) (balance pool : Nat) :
    (accountEntry p access fee o balance pool).verdict = .ready ↔ initialCost p access fee ≤ o.limit := by
  have sized := Intrinsic.envelope (Intrinsic.counts p.data access).1 room Intrinsic.schedule.2.2.2.1
  rw [accountEntry,Intrinsic.readyIff sized amount,Intrinsic.listPrice]
  simp [Intrinsic.fixed,Intrinsic.code,Intrinsic.surcharge,Intrinsic.Destination.commit,initialCost]

-- The declared limit is the only gas input. Entry supplies both the
-- computed intrinsic price and the gas available to the interpreter.
theorem accountRun (width : p.code.length+32 < 2^63) (profile : supported p)
    (room : payload (measure p.data access) ≤ Intrinsic.accountLimit)
    (amount : extra .account scheme = some fee) (admission : gate o balance pool = .ok)
    (value : o.value = p.value) (ready : initialCost p access fee ≤ o.limit)
    (block : before + pool = limit) (bounded : limit < 2^63) :
    let entry := accountEntry p access fee o balance pool
    let gas := entry.purchase.left
    entry.verdict = .ready ∧ gas + initialCost p access fee = o.limit ∧
     ∃ tr qs, run p (gas+1) (start p gas) = some tr ∧ Result p gas (start p gas) tr ∧
       Settled p o gas (initialCost p access fee) before pool balance limit tr qs ∧
       (∀ other, Executes p (start p gas) other → other = tr) := by
  have ok := GasFees.accepted.mp admission
  have entry := (accountReady room amount o balance pool).mpr ready
  have sized := Intrinsic.envelope (Intrinsic.counts p.data access).1 room Intrinsic.schedule.2.2.2.1
  have gas := (Intrinsic.entryExact sized amount ok (d := .call) entry).2.1
  rw [Intrinsic.listPrice] at gas
  simp only [Intrinsic.fixed,Intrinsic.code,Intrinsic.surcharge,Intrinsic.Destination.commit,
    Nat.add_zero,show (Intrinsic.Destination.call == .coin) = false by rfl,
    show (Intrinsic.Destination.call == .data) = false by rfl,Bool.or_self,Bool.false_eq_true,
    show Intrinsic.Destination.call ≠ .create by decide,↓reduceIte] at gas
  have exact : (accountEntry p access fee o balance pool).purchase.left + initialCost p access fee =
      o.limit := gas
  have limitGas := ok.gasRoom
  exact ⟨entry,exact,publicRun width profile (by omega) ok value
    ((Nat.add_comm _ _).trans exact) block (by omega)⟩

-- GetHashFn memoizes a prefix of the supplied contiguous history. At the
-- first query the parent value is in the header. Each additional entry
-- comes from the next older header, until the requested number or a miss.
structure History where
  cache : List Nat
  older : List Nat

def fill : Nat → History → History
  | 0,h => h
  | _+1,⟨cache,[]⟩ => ⟨cache,[]⟩
  | n+1,⟨cache,x::xs⟩ => fill n ⟨cache++[x],xs⟩

def History.values (h : History) := h.cache ++ h.older

theorem fillExact (n : Nat) (h : History) :
    fill n h = ⟨h.cache ++ h.older.take n,h.older.drop n⟩ := by
  induction n generalizing h with
  | zero => simp [fill]
  | succ n ih =>
    obtain ⟨cache,older⟩ := h
    cases older with
    | nil => simp [fill]
    | cons x xs => simp [fill,ih]

theorem fillSize (n : Nat) (h : History) :
    (fill n h).values = h.values ∧
    (fill n h).cache.length = min (h.cache.length+n) h.values.length := by
  rw [fillExact]
  simp only [History.values,List.append_assoc,List.take_append_drop,List.length_append,List.length_take]
  exact ⟨trivial,by omega⟩

def cached (height index : Nat) (h : History) : Nat × History :=
  if requested height index then
    let init := if h.cache.isEmpty then fill 1 h else h
    let i := height-index-1
    let last := fill (i+1-init.cache.length) init
    (last.cache[i]?.getD 0,last)
  else (0,h)

theorem fillRead (h : History) (i : Nat) :
    let last := fill (i+1-h.cache.length) h
    last.cache[i]? = h.values[i]? ∧ last.values = h.values ∧
      last.cache.length = min (max h.cache.length (i+1)) h.values.length := by
  let endState := fill (i+1-h.cache.length) h
  obtain ⟨same,size⟩ := fillSize (i+1-h.cache.length) h
  have len : endState.cache.length = min (max h.cache.length (i+1)) h.values.length := by
    rw [show endState.cache.length = _ from size]
    omega
  refine ⟨?_,same,len⟩
  change endState.cache[i]? = _
  rw [← same]
  change endState.cache[i]? = (endState.cache ++ endState.older)[i]?
  by_cases seen : i < endState.cache.length
  · exact (List.getElem?_append_left seen).symm
  · have short : endState.values.length ≤ i := by change endState.values = _ at same; rw [same]; omega
    unfold History.values at short
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none short]

theorem cachedExact (c : Context) (index : Nat) (h : History) (same : h.values = c.history)
    (bounded : h.cache.length ≤ 256) :
    let out := cached (VMMemory.low c.number) index h
    out.1 = previous c index ∧ out.2.values = c.history ∧
      h.cache.length ≤ out.2.cache.length ∧ out.2.cache.length ≤ 256 := by
  simp only [cached,previous]
  split
  next valid =>
    let first := if h.cache.isEmpty then fill 1 h else h
    have init : first.values = c.history ∧ h.cache.length ≤ first.cache.length ∧
        first.cache.length ≤ 256 := by
      unfold first
      split
      next empty =>
        have count : h.cache.length = 0 := by simp at empty; rw [empty]; rfl
        obtain ⟨all,sz⟩ := fillSize 1 h
        refine ⟨all.trans same,?_⟩
        simp only [History.values,List.length_append] at sz
        omega
      · exact ⟨same,Nat.le_refl _,bounded⟩
    obtain ⟨read,values,len⟩ := fillRead first (VMMemory.low c.number-index-1)
    have span := (requestedRange (VMMemory.lowBound c.number) index).mp valid
    have room : first.cache.length ≤ first.values.length := by
      simp [History.values]
    refine ⟨?_,values.trans init.1,?_⟩
    · rw [← init.1]
      exact congrArg (fun o : Option Nat => o.getD 0) read
    · rw [len]
      omega
  · exact ⟨rfl,same,Nat.le_refl _,bounded⟩

def series (height : Nat) : List Nat → History → List Nat × History
  | [],h => ([],h)
  | i::is,h =>
    let (val,next) := cached height i h
    let (more,last) := series height is next
    (val::more,last)

theorem cacheSeries (c : Context) (queries : List Nat) (h : History)
    (same : h.values = c.history) (bounded : h.cache.length ≤ 256) :
    let out := series (VMMemory.low c.number) queries h
    out.1 = queries.map (previous c) ∧ out.2.values = c.history ∧
      h.cache.length ≤ out.2.cache.length ∧ out.2.cache.length ≤ 256 := by
  induction queries generalizing h with
  | nil => exact ⟨rfl,same,Nat.le_refl _,bounded⟩
  | cons i is ih =>
    obtain ⟨value,visible,growth,size⟩ := cachedExact c i h same bounded
    obtain ⟨values,after,later,limit⟩ := ih _ visible size
    simp only [series,List.map_cons]
    exact ⟨congr (congrArg List.cons value) values,after,Nat.le_trans growth later,limit⟩

-- StateDB.Prepare with the launch account-access and coinbase rules.
def preparedAddresses (c : Context) (sender target : Nat) (access : List Access) :=
  sender :: target :: c.coinbase :: (c.natives ++ access.map Access.address)

theorem preparedExact (c : Context) (sender target addr : Nat) (access : List Access) :
    addr ∈ preparedAddresses c sender target access ↔
      addr = sender ∨ addr = target ∨ addr = c.coinbase ∨ addr ∈ c.natives ∨
      ∃ item ∈ access, item.address = addr := by
  simp [preparedAddresses]

end Ghost.VMFlow

#print axioms Ghost.VMFlow.warmExact
#print axioms Ghost.VMFlow.accountReady
#print axioms Ghost.VMFlow.accountRun
#print axioms Ghost.VMFlow.fillExact
#print axioms Ghost.VMFlow.fillSize
#print axioms Ghost.VMFlow.fillRead
#print axioms Ghost.VMFlow.cachedExact
#print axioms Ghost.VMFlow.cacheSeries
#print axioms Ghost.VMFlow.preparedExact
