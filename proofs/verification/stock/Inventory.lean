import Books

namespace Ghost.Stock
open Opening Journal

/-- One amount per outstanding coin and one reserve per live data
    item. Equal amounts can occur any number of times. The source of
    each withdrawal is an explicit premise, not inferred from a sum. -/
structure Inventory where
  coins : List Nat
  items : Nat
  deriving DecidableEq, Repr

def coins (s : Inventory) := s.coins.sum
def dataHeld (s : Inventory) := nodeReserve * s.items
def total (s : Inventory) := coins s + dataHeld s
def empty : Inventory := ⟨[],0⟩

def add (s : Inventory) (amount : Nat) :=
  if amount = 0 then s else {s with coins := amount :: s.coins}

def deposit (s : Inventory) (amount : Nat) : Kind → Inventory
  | .coinV2 => add s amount
  | .dataV2 => {s with items := s.items + 1}

def cost (amount : Nat) : Kind → Nat
  | .coinV2 => amount
  | .dataV2 => nodeReserve

theorem reserveValue : nodeReserve = 250000000000000000 := by decide

theorem added (s v) :
    coins (add s v) = coins s + v ∧ (add s v).items = s.items ∧
    total (add s v) = total s + v := by
  unfold add
  split
  next zero => simp [zero]
  next =>
    simp only [coins,total,dataHeld,List.sum_cons]
    exact ⟨Nat.add_comm _ _,trivial,by rw [Nat.add_assoc,Nat.add_comm v]⟩

theorem deposited (s v k) :
    total (deposit s v k) = total s + cost v k := by
  cases k with
  | coinV2 => exact (added s v).2.2
  | dataV2 => simp [deposit,cost,total,coins,dataHeld,Nat.mul_add,Nat.add_assoc]

/-- Consume exactly one occurrence of a coin with the opening's
    amount. Only a nonzero change remains in the live inventory. -/
inductive Exchange : Inventory → Nat → Nat → Inventory → Prop where
  | use (before after : List Nat) (items input change : Nat) :
      Exchange ⟨before ++ input :: after,items⟩ input change
        (add ⟨before ++ after,items⟩ change)

theorem exchanged {s t input change} (h : Exchange s input change t) :
    input ∈ s.coins ∧ s.items = t.items ∧ coins s + change = coins t + input ∧
    total s + change = total t + input := by
  cases h with
  | use before after items input change =>
    have addOne := added ⟨before ++ after,items⟩ change
    rw [addOne.1,addOne.2.1,addOne.2.2]
    simp [coins,total,dataHeld]
    omega

theorem enough {s t input change} (h : Exchange s input change t) :
    input ≤ coins s := by
  cases h
  simp only [coins,List.sum_append_nat,List.sum_cons]
  omega

inductive Applied (o : Terms) : Inventory → Request → Inventory → Prop where
  | put (s k leaf) : Applied o s (.deposit k leaf) (deposit s o.value k)
  | withdraw {s t} {u : Use} (coin : u.kind = .coinV2) (take : Exchange s u.input.value u.change t) :
      Applied o s (.spend u) t
  | resolve {cs n} {u : Use} (doc : u.kind = .dataV2) :
      Applied o ⟨cs,n+1⟩ (.spend u) ⟨cs,n⟩

theorem fromDeposit (s : Inventory) (o : Terms) (k : Kind) (leaf : Digest) :
    total s + inflow o (.deposit k leaf) =
    total (deposit s o.value k) + outflow o (.deposit k leaf) := by
  simp only [outflow,Nat.add_zero,deposited]
  cases k <;> rfl

theorem fromCoin {K s t} {u : Use} (o : Terms) (take : Exchange s u.input.value u.change t)
    (ok : Verified K u) :
    total s + inflow o (.spend u) = total t + outflow o (.spend u) := by
  have conservation := (budget ok).2.1
  have change := (exchanged take).2.2.2
  simp only [inflow,outflow,Nat.add_zero]
  apply Nat.add_right_cancel (m := u.change)
  rw [change,Nat.add_assoc,conservation]

theorem fromData {u : Use} (cs n) (o : Terms) (doc : u.kind = .dataV2) :
    total ⟨cs,n+1⟩ + inflow o (.spend u) =
    total ⟨cs,n⟩ + outflow o (.spend u) := by
  have d : u.debit = nodeReserve := by rw [Use.debit,doc]
  have v : total ⟨cs,n+1⟩ = total ⟨cs,n⟩ + nodeReserve := by
    have h := deposited ⟨cs,n⟩ 0 .dataV2
    simp only [deposit,cost] at h
    exact h
  exact (Nat.add_zero _).trans (v.trans (congrArg (fun a => total ⟨cs,n⟩ + a) d.symm))

theorem appliedValue {K o s r t} (h : Applied o s r t)
    (valid : ∀ u, r = .spend u → Verified K u) :
    total s + inflow o r = total t + outflow o r := by
  cases h with
  | put s k leaf => exact fromDeposit s o k leaf
  | withdraw _ take => exact fromCoin o take (valid _ rfl)
  | resolve doc => exact fromData _ _ o doc

theorem documentCost {o s t u} (h : Applied o s (.spend u) t)
    (doc : u.kind = .dataV2) :
    s.coins = t.coins ∧ s.items = t.items + 1 ∧ dataHeld s = dataHeld t + nodeReserve := by
  cases h with
  | withdraw coin => rw [doc] at coin; contradiction
  | resolve => simp [dataHeld,Nat.mul_add]

end Ghost.Stock

#print axioms Ghost.Stock.reserveValue
#print axioms Ghost.Stock.added
#print axioms Ghost.Stock.deposited
#print axioms Ghost.Stock.exchanged
#print axioms Ghost.Stock.enough
#print axioms Ghost.Stock.fromDeposit
#print axioms Ghost.Stock.fromCoin
#print axioms Ghost.Stock.fromData
#print axioms Ghost.Stock.appliedValue
#print axioms Ghost.Stock.documentCost
