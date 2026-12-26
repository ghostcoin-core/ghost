import StoreRules

namespace Ghost.VMCalls

open Ghost.VMMemory (lowSmall modulus)

theorem storeConstants :
    sentry = 2300 ∧ cleanSet = 20000 ∧ coldLoad = 2100 ∧ warmRead = 100 ∧
      cleanReset = 2900 ∧ clearCredit = 4800 := by decide

theorem storeSentry (gas o c v : Nat) (warm : Bool) :
    (checkStore gas o c v warm = none ↔ gas ≤ 2300) ∧
    (checkStore gas o c v warm = some (storeQuote o c v warm) ↔ gas > 2300) := by
  unfold checkStore sentry
  split <;> simp_all

theorem clearOriginal {o : Nat} (nonzero : o ≠ 0) (warm : Bool) :
    storeQuote o o 0 warm = ⟨if warm then 2900 else 5000,0,4800,0⟩ := by
  cases warm <;> simp [storeQuote,nonzero,clearCredit,cleanReset,coldLoad]

theorem restoreCleared {o : Nat} (nonzero : o ≠ 0) (warm : Bool) :
    storeQuote o 0 o warm = ⟨if warm then 100 else 2200,4800,0,2800⟩ := by
  cases warm <;> simp [storeQuote,nonzero,Ne.symm nonzero,clearCredit,cleanReset,coldLoad,warmRead]

theorem restoreCreated {c : Nat} (nonzero : c ≠ 0) (warm : Bool) :
    storeQuote 0 c 0 warm = ⟨if warm then 100 else 2200,0,0,19900⟩ := by
  cases warm <;> simp [storeQuote,nonzero,Ne.symm nonzero,cleanSet,coldLoad,warmRead]

-- Slot identity is its fixed position in a finite list. The original
-- column stays fixed for the entire transaction. Each cleared original
-- slot accounts for a refundable credit. A first write also pays for
-- the credit due if a later write restores that original value.
structure Cell where
  original : Nat
  current : Nat

def Cell.pending (c : Cell) :=
  if c.original ≠ 0 ∧ c.current = 0 then clearCredit else 0

def Cell.reserve (c : Cell) :=
  if c.original = c.current then 0 else
  if c.original = 0 then cleanSet - warmRead else cleanReset - warmRead

def Cell.write (c : Cell) (value : Nat) := {c with current := value}

def Cell.quote (c : Cell) (value : Nat) (warm : Bool) := storeQuote c.original c.current value warm

theorem cellBound (c : Cell) : 7*c.pending ≤ 12*c.reserve := by
  simp only [Cell.pending,Cell.reserve,clearCredit,cleanReset,coldLoad,cleanSet,warmRead]
  split <;> split <;> try split
  all_goals omega

theorem cellUpdate (c : Cell) (v : Nat) (warm : Bool) :
    let q := c.quote v warm
    q.remove ≤ c.pending ∧ c.pending - q.remove + q.add = (c.write v).pending ∧
    (c.write v).reserve + q.restore + 100 ≤ c.reserve + q.cost ∧
    q.cost ≤ 22100 ∧ q.add + q.restore ≤ 19900 := by
  simp only [Cell.quote,storeQuote,Cell.write,Cell.pending,Cell.reserve,
    clearCredit,cleanReset,cleanSet,coldLoad,warmRead]
  split <;> repeat' first | omega | dsimp only | split


def credits (cells : List Cell) := (cells.map Cell.pending).sum
def reserves (cells : List Cell) := (cells.map Cell.reserve).sum

theorem covered (cells : List Cell) : 7*credits cells ≤ 12*reserves cells := by
  induction cells with
  | nil => simp [credits,reserves]
  | cons c cs ih =>
    have head := cellBound c
    unfold credits reserves at *
    simp only [List.map_cons,List.sum_cons]
    omega

theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem replace (pre post : List Cell) (c : Cell) (value : Nat) (warm : Bool) :
    let before := pre ++ c :: post
    let after := pre ++ c.write value :: post
    let q := c.quote value warm
    q.remove ≤ credits before ∧ credits before - q.remove + q.add = credits after ∧
    reserves after + q.restore + 100 ≤ reserves before + q.cost := by
  obtain ⟨remove,amount,cost,_⟩ := cellUpdate c value warm
  simp only [credits,reserves,List.map_append,sumAppend,List.map_cons,List.sum_cons]
  omega

-- Counter = cumulative restoration credits + still cleared slots.
-- Each slot's reserve covers a later restoration even if the slot is
-- rewritten many times or changes are interleaved across other slots.
structure CounterInvariant (budget gas counter : Nat) (cells : List Cell) : Prop where
  width : budget < 2^63
  clears : credits cells ≤ counter
  paid : counter - credits cells + reserves cells + gas ≤ budget

variable {budget gas counter : Nat} {cells : List Cell}

theorem counterRoom (bounded : CounterInvariant budget gas counter cells) : counter < modulus := by
  have cost := covered cells
  obtain ⟨width,clears,paid⟩ := bounded
  unfold modulus
  omega

theorem afterDebit (bounded : CounterInvariant budget gas counter cells) {left : Nat}
    (spent : left ≤ gas) : CounterInvariant budget left counter cells := by
  obtain ⟨width,clears,paid⟩ := bounded
  exact ⟨width,clears,by omega⟩

-- Dynamic pricing changes the counter before UseGas or the handler's
-- read-only check. Bound even those intermediate additions without a
-- successful-debit assumption.
theorem quotedCounter {pre post : List Cell} {c : Cell}
    (bounded : CounterInvariant budget gas counter (pre ++ c :: post))
    (value : Nat) (warm : Bool) :
    let q := c.quote value warm
    q.remove ≤ counter ∧ counter + q.add + q.restore < modulus ∧
      q.update counter = some (counter - q.remove + q.add + q.restore) := by
  have reserve := covered (pre ++ c :: post)
  have less := (replace pre post c value warm).1
  have additions := (cellUpdate c value warm).2.2.2.2
  obtain ⟨width,clears,paid⟩ := bounded
  let q := c.quote value warm
  change q.remove ≤ _ at less
  change q.add + q.restore ≤ 19900 at additions
  have room : counter + q.add + q.restore < modulus := by unfold modulus; omega
  refine ⟨Nat.le_trans less clears,room,?_⟩
  have first : counter - q.remove + q.add < modulus := by omega
  have second : counter - q.remove + q.add + q.restore < modulus := by omega
  change q.update counter = _
  rw [StoreCharge.update,if_neg (by omega),lowSmall first,lowSmall second]

theorem fullCounter {pre post : List Cell} {c : Cell} {value : Nat} {warm : Bool}
    (bounded : CounterInvariant budget gas counter (pre ++ c :: post))
    (paid : (c.quote value warm).cost ≤ gas) :
    let q := c.quote value warm
    ∃ after, q.update counter = some after ∧
      after + credits (pre ++ c :: post) =
        counter + credits (pre ++ c.write value :: post) + q.restore ∧
      CounterInvariant budget (gas-q.cost) after (pre ++ c.write value :: post) := by
  let q := c.quote value warm
  let after := counter - q.remove + q.add + q.restore
  have exactUpdate := (quotedCounter bounded value warm).2.2
  have cost : q.cost ≤ gas := paid
  obtain ⟨remove,amount,reserve⟩ := replace pre post c value warm
  obtain ⟨width,clears,old⟩ := bounded
  change q.remove ≤ _ at remove
  change _ - q.remove + q.add = _ at amount
  change _ + q.restore + 100 ≤ _ + q.cost at reserve
  have next : CounterInvariant budget (gas-q.cost) after (pre ++ c.write value :: post) :=
    ⟨width,by unfold after; omega,by unfold after; omega⟩
  refine ⟨after,exactUpdate,?_,next⟩
  change after + _ = _ + q.restore
  unfold after
  omega

-- A trace specifies only successful bytecode debits and slot updates,
-- with no requirement that any counter mutation has succeeded.
inductive Stores : Nat → List Cell → Nat → List Cell → List StoreCharge → Prop
  | done (gas : Nat) (cells : List Cell) : Stores gas cells gas cells []
  | debit {gas left last : Nat} {before after : List Cell} {qs : List StoreCharge}
      (cost : left ≤ gas) (next : Stores left before last after qs) :
      Stores gas before last after qs
  | write {gas last value : Nat} {warm : Bool} {pre post after : List Cell} {c : Cell} {qs : List StoreCharge}
      (enough : sentry < gas) (paid : (c.quote value warm).cost ≤ gas)
      (next : Stores (gas-(c.quote value warm).cost) (pre ++ c.write value :: post) last after qs) :
      Stores gas (pre ++ c :: post) last after (c.quote value warm :: qs)

def applyCharges (counter : Nat) : List StoreCharge → Option Nat
  | [] => some counter
  | q :: qs => (q.update counter).bind fun c => applyCharges c qs

theorem storeTrace {last : Nat} {after : List Cell} {qs : List StoreCharge}
    (trace : Stores gas cells last after qs) (bounded : CounterInvariant budget gas counter cells) :
    ∃ final, applyCharges counter qs = some final ∧
      CounterInvariant budget last final after ∧
      final + credits cells = counter + credits after + (qs.map StoreCharge.restore).sum := by
  induction trace generalizing counter with
  | done => exact ⟨_,rfl,bounded,by simp⟩
  | debit cost _ ih => exact ih (afterDebit bounded cost)
  | write enough paid _ ih =>
    obtain ⟨next,charged,change,ready⟩ := fullCounter bounded paid
    obtain ⟨final,result,ok,total⟩ := ih ready
    refine ⟨final,?_,ok,?_⟩
    · simp [applyCharges,charged,result]
    · simp only [List.map_cons,List.sum_cons]
      omega

def clean (initial : List Nat) : List Cell := initial.map fun v => ⟨v,v⟩

theorem cleanCells (initial : List Nat) :
    credits (clean initial) = 0 ∧ reserves (clean initial) = 0 := by
  induction initial with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    unfold credits reserves clean at *
    simp only [List.map_cons,List.sum_cons,Cell.pending,Cell.reserve,ih.1,ih.2]
    simp

theorem fromClean {initial : List Nat} {last : Nat} {after : List Cell} {qs : List StoreCharge}
    (width : gas < 2^63) (trace : Stores gas (clean initial) last after qs) :
    ∃ final, applyCharges 0 qs = some final ∧ final < modulus ∧
      final = credits after + (qs.map StoreCharge.restore).sum ∧ 7*final ≤ 12*(gas-last) := by
  obtain ⟨empty,zero⟩ := cleanCells initial
  have start : CounterInvariant gas gas 0 (clean initial) := ⟨width,by omega,by omega⟩
  obtain ⟨final,result,bound,amount⟩ := storeTrace trace start
  have cost := covered after
  have paid := bound.paid
  exact ⟨final,result,counterRoom bound,by omega,by omega⟩

end Ghost.VMCalls

#print axioms Ghost.VMCalls.storeConstants
#print axioms Ghost.VMCalls.storeSentry
#print axioms Ghost.VMCalls.clearOriginal
#print axioms Ghost.VMCalls.restoreCleared
#print axioms Ghost.VMCalls.restoreCreated
#print axioms Ghost.VMCalls.cellBound
#print axioms Ghost.VMCalls.cellUpdate
#print axioms Ghost.VMCalls.covered
#print axioms Ghost.VMCalls.sumAppend
#print axioms Ghost.VMCalls.replace
#print axioms Ghost.VMCalls.counterRoom
#print axioms Ghost.VMCalls.afterDebit
#print axioms Ghost.VMCalls.quotedCounter
#print axioms Ghost.VMCalls.fullCounter
#print axioms Ghost.VMCalls.storeTrace
#print axioms Ghost.VMCalls.cleanCells
#print axioms Ghost.VMCalls.fromClean
