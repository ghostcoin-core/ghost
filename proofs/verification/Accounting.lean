import Retained

/- Accounting for the successful, ordinary transitions above. Balance
   additions are mathematical credits. Their realization in the backing
   account store is an explicit implementation obligation. -/
namespace Ghost.Opening

def Use.change (u : Use) : Nat :=
  match u.kind with
  | .coinV2 => amount (hidden u.witness changeCommitment)
  | .dataV2 => 0

def Use.debit (u : Use) : Nat :=
  match u.kind with
  | .coinV2 => u.packet.out + u.packet.fee
  | .dataV2 => nodeReserve

def Use.forfeit (u : Use) : Nat :=
  match u.kind with
  | .coinV2 => 0
  | .dataV2 => nodeReserve - u.packet.fee

def Use.gross (u : Use) := u.packet.out + u.change + u.packet.fee + u.forfeit

theorem coinValue {K x t} (h : CoinVerified K x t) :
    amount (hidden t coin.commitmentRow) < 2^96 ∧ x.out < 2^96 ∧
    amount (hidden t changeCommitment) < 2^96 ∧ x.fee < 2^96 ∧
    amount (hidden t coin.commitmentRow) = x.out + amount (hidden t changeCommitment) + x.fee := by
  have eq := conservation h.2.2
  rw [(amountFields x).1, (amountFields x).2.1] at eq
  exact eq

theorem budget {K u} (h : Verified K u) :
    u.gross = u.input.value ∧ u.debit + u.change = u.input.value ∧
    u.debit = u.packet.out + u.packet.fee + u.forfeit ∧ u.debit < 2^96 := by
  obtain ⟨act,x,t⟩ := u
  cases act with
  | coin =>
    have hv := coinValue (show CoinVerified K x t from h)
    simp only [Use.gross, Use.input, Use.change, Use.kind, Use.forfeit, Use.debit]
    omega
  | release =>
    change DataVerified K x t nodeRelease at h
    have zero := h.2.2.1
    have fee := h.2.2.2.1
    simp only [Use.gross, Use.input, Use.change, Use.kind, Use.forfeit, Use.debit]
    unfold nodeReserve reserve at *
    omega
  | revoke =>
    change DataVerified K x t nodeRevoke at h
    have zero := h.2.2.1
    have fee := h.2.2.2.1
    simp only [Use.gross, Use.input, Use.change, Use.kind, Use.forfeit, Use.debit]
    unfold nodeReserve reserve at *
    omega

-- Gross counts the retained successor once. Spending the successor later
-- is charged to that new opening. A data reserve has no successor.
theorem oneInputBudget {K s es} (a : Input) (sound : Sound K es)
    (stable : Stable (a.slot K) s es) :
    let wins := uses a (replay s es).2
    (wins.map Use.gross).sum = wins.length * a.value ∧
    (wins.map Use.gross).sum ≤ a.value ∧
    (s (a.slot K) ≠ 0 → (wins.map Use.gross).sum = 0) := by
  dsimp only
  have bound := onePerOpening a sound stable
  cases eq : uses a (replay s es).2 with
  | nil => simp
  | cons u us =>
    have m : u ∈ uses a (replay s es).2 := by rw [eq]; exact List.mem_cons_self
    obtain ⟨mem,id⟩ := memUses.mp m
    have value := (budget (verifiedWin sound mem)).1
    rw [id] at value
    rw [eq] at bound
    cases us with
    | nil =>
      have fresh : s (a.slot K) = 0 := by
        by_cases occupied : s (a.slot K) = 0
        · exact occupied
        have no := previouslyUsed a sound stable occupied
        rw [no] at m
        contradiction
      simp [value, fresh]
    | cons => simp only [List.length_cons] at bound; omega

theorem ledgerConstants :
    slotIn = 0 ∧ slotOut = 1 ∧ slotIn ≠ slotOut ∧
    gasCoin = 26614792 ∧ gasData = 26333252 ∧ feeSteps = 1 ∧ nodeReserve = reserve :=
  by decide +kernel

def Use.gas (u : Use) := match u.kind with
  | .coinV2 => gasCoin
  | .dataV2 => gasData

-- Only one price step in the selected source. The guard on every
-- operation rejects overflow. Reference belongs to the matching current
-- or prior fee window. Base is the including block's base fee.
def price (reference : Nat) := reference + reference / 8 + reference / 20000 + 1
def basePart (u : Use) (reference : Nat) := u.gas * price reference
def quote (u : Use) (reference : Nat) :=
  let b := basePart u reference
  b + (b / 10 + if b % 10 = 0 then 0 else 1)
def burn (u : Use) (reference base : Nat) := u.gas * max base (price reference)
def tip (u : Use) (reference base : Nat) := u.packet.fee - burn u reference base

structure FeeAccepted (u : Use) (reference base : Nat) : Prop where
  window : quote u reference = u.packet.fee
  covered : burn u reference base ≤ u.packet.fee

theorem feeSplit {K u r b} (h : Verified K u) (fee : FeeAccepted u r b) :
    tip u r b + burn u r b = quote u r ∧
    u.packet.out + tip u r b + burn u r b + u.forfeit = u.debit ∧
    u.packet.out + tip u r b + burn u r b + u.forfeit + u.change = u.input.value := by
  have a := fee.window
  have bnd := fee.covered
  have hv := budget h
  unfold tip
  omega

-- Two private ledgers would double count the common pool. Use one pair of
-- monotonically increasing node totals and one aggregate of public balances.
structure Book where
  incoming : Nat
  outgoing : Nat
  liquid : Nat
  retired : Nat

def Book.held (s : Book) := s.incoming - s.outgoing
def Book.stock (s : Book) := s.liquid + s.held + s.retired
def Book.valid (s : Book) := s.outgoing ≤ s.incoming ∧ s.incoming < 2^256

def Book.lock (s : Book) (amount : Nat) : Option Book :=
  if amount ≤ s.liquid ∧ s.incoming + amount < 2^256 then
    some { s with incoming := s.incoming + amount, liquid := s.liquid - amount }
  else none

def Book.pay (s : Book) (u : Use) (r b : Nat) : Option Book :=
  if u.debit ≤ s.held ∧ s.outgoing + u.debit < 2^256 then
    some { s with outgoing := s.outgoing + u.debit,
                  liquid := s.liquid + u.packet.out + tip u r b,
                  retired := s.retired + burn u r b + u.forfeit }
  else none

theorem lockBalance {s next : Book} {v} (h : s.valid) (ok : s.lock v = some next) :
    next.valid ∧ next.stock = s.stock ∧ next.held = s.held + v ∧
    next.liquid + v = s.liquid ∧ next.retired = s.retired := by
  unfold Book.lock at ok
  split at ok
  · cases ok
    simp only [Book.valid, Book.stock, Book.held, and_true] at *
    omega
  · contradiction

theorem payBalance {K u r b} {s next : Book} (h : s.valid)
    (proof : Verified K u) (fee : FeeAccepted u r b) (ok : s.pay u r b = some next) :
    next.valid ∧ next.stock = s.stock ∧ next.held + u.debit = s.held ∧
    next.liquid = s.liquid + u.packet.out + tip u r b ∧
    next.retired = s.retired + burn u r b + u.forfeit := by
  have split := (feeSplit proof fee).2.1
  unfold Book.pay at ok
  split at ok
  · cases ok
    simp only [Book.valid, Book.stock, Book.held, and_true] at *
    omega
  · contradiction

-- No issuance, other transaction fees or unrelated transfers are modelled
-- here. These are the debits and credits of the ordinary operations only.
inductive Changes (K : Hash) : Book → Book → Prop
  | unchanged (s) : Changes K s s
  | deposit {a b v} (ok : a.lock v = some b) : Changes K a b
  | payment {a b u r base} (proof : Verified K u) (fee : FeeAccepted u r base)
      (ok : a.pay u r base = some b) : Changes K a b
  | together {a b c} (first : Changes K a b) (last : Changes K b c) : Changes K a c

theorem sharedBalance {K s next} (h : s.valid) (steps : Changes K s next) :
    next.valid ∧ next.stock = s.stock := by
  induction steps with
  | unchanged => exact ⟨h, rfl⟩
  | deposit ok =>
    have done := lockBalance h ok
    exact ⟨done.1, done.2.1⟩
  | payment hv fee ok =>
    have done := payBalance h hv fee ok
    exact ⟨done.1, done.2.1⟩
  | together _ _ f g =>
    have x := f h
    have y := g x.1
    exact ⟨y.1, y.2.trans x.2⟩

-- A failed update restores the snapshot, including all outgoing value.
def save (s : Book) (result : Option Book) (retained : Bool) : Book :=
  if retained then result.getD s else s

theorem noPartialChange (s : Book) (attempt : Option Book) (kept : Bool) :
    save s attempt false = s ∧ save s none kept = s := by
  cases kept <;> exact ⟨rfl, rfl⟩

theorem dataReserveSettlement {K u r b} (proof : Verified K u)
    (fee : FeeAccepted u r b) (d : u.kind = .dataV2) :
    u.packet.out = 0 ∧ u.change = 0 ∧
    tip u r b + burn u r b + u.forfeit = nodeReserve := by
  have zero : u.packet.out = 0 := by
    obtain ⟨act,x,t⟩ := u
    cases act with
    | coin => contradiction
    | release | revoke => exact proof.2.2.1
  have split := (feeSplit proof fee).2.1
  rw [zero, Nat.zero_add, Use.debit, d] at split
  exact ⟨zero, by simp [Use.change,d], split⟩

end Ghost.Opening
#print axioms Ghost.Opening.coinValue
#print axioms Ghost.Opening.budget
#print axioms Ghost.Opening.oneInputBudget
#print axioms Ghost.Opening.ledgerConstants
#print axioms Ghost.Opening.feeSplit
#print axioms Ghost.Opening.lockBalance
#print axioms Ghost.Opening.payBalance
#print axioms Ghost.Opening.sharedBalance
#print axioms Ghost.Opening.noPartialChange
#print axioms Ghost.Opening.dataReserveSettlement
