import MixedRetain

namespace Ghost.DataFlow

open Ghost.Opening (Holder)
open Ghost.ValueFlow (Op)

def program (r : Block) (as : List Item) := as.flatMap (writes r)
def income (as : List Item) := (as.map Item.received).sum
def exits (as : List Item) := (as.map Item.released).sum
def lost (as : List Item) := (as.map Item.forfeit).sum
def burned (r : Block) (as : List Item) := (as.map (burn r.base)).sum
def tips (r : Block) (as : List Item) := (as.map (tip r.base)).sum
def fees (as : List Item) := (as.map Item.fee).sum

structure Effect (xs : List Holder) (r : Block) (as : List Item)
    (room : Nat) (q u : Ledger) : Prop where
  legal : ValueFlow.Block xs q.coin.state (program r as) u.coin.state
  inRange : used as ≤ room
  split : fees as = tips r as + burned r as
  incoming : u.coin.state.pool.incoming = q.coin.state.pool.incoming + income as
  outgoing : u.coin.state.pool.outgoing = q.coin.state.pool.outgoing + exits as
  retired : u.coin.state.retired = q.coin.state.retired + (burned r as + lost as)

variable {xs : List Holder} {p q u v : Ledger} {room : Nat} {a : Item} {r : Block}
  {as bs : List Item}

theorem nothing (xs : List Holder) (q : Ledger) (r : Block) (room : Nat) :
    Effect xs r [] room q q :=
  ⟨.unmetered (.done _),Nat.zero_le _,rfl,rfl,rfl,rfl⟩

theorem Effect.cons (valid : Valid q) (hdr : fits xs q r)
    (first : one xs p q r room a = some u)
    (tail : Effect xs r as (room - a.gas) u v) : Effect xs r (a :: as) room q v := by
  obtain ⟨gas,split⟩ := gasAndFees (taken first).1
  obtain ⟨received,released,retired,_⟩ := changes first
  constructor
  · exact .join (action valid hdr first) tail.legal
  · have room' := tail.inRange
    change a.gas + used as ≤ room
    omega
  · change a.fee + fees as = tip r.base a + tips r as + (burn r.base a + burned r as)
    rw [split,tail.split]
    omega
  · rw [tail.incoming,received,Nat.add_assoc]
    rfl
  · rw [tail.outgoing,released,Nat.add_assoc]
    rfl
  · change v.coin.state.retired = q.coin.state.retired +
      (burn r.base a + burned r as + (a.forfeit + lost as))
    rw [tail.retired,retired]
    omega

theorem effect (valid : Valid q) (hdr : fits xs q r)
    (yes : many xs p r q room as = some u) : Effect xs r as room q u := by
  induction as generalizing q room with
  | nil => cases yes; exact nothing _ _ _ _
  | cons a as ih =>
    rw [many] at yes
    cases h : one xs p q r room a with
    | none => simp [h] at yes
    | some t =>
      rw [h,Option.bind_some] at yes
      exact Effect.cons valid hdr h (ih (afterOne valid hdr h) (fitStable hdr h) yes)

theorem ordered (xs : List Holder) (p q : Ledger) (r : Block) (room : Nat) (as bs : List Item) :
    many xs p r q room (as ++ bs) =
      (many xs p r q room as).bind fun u => many xs p r u (room - used as) bs := by
  induction as generalizing q room with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,many,Option.bind_assoc]
    cases h : one xs p q r room a with
    | none => rfl
    | some t =>
      rw [Option.bind_some,Option.bind_some,ih]
      rw [show room - a.gas - used as = room - used (a :: as)
        from Nat.sub_sub room a.gas (used as)]

theorem prefixEffect (valid : Valid q) (hdr : fits xs q r)
    (yes : many xs p r q room (as ++ bs) = some u) :
    ∃ t, many xs p r q room as = some t ∧ Valid t ∧ Effect xs r as room q t ∧
      many xs p r t (room - used as) bs = some u := by
  rw [ordered] at yes
  cases h : many xs p r q room as with
  | none => simp [h] at yes
  | some t =>
    rw [h,Option.bind_some] at yes
    exact ⟨t,rfl,(sequenceKeeps valid hdr h).1,effect valid hdr h,yes⟩

theorem totals (valid : Valid q) (yes : step xs q r = some u) :
    u.coin.parent = ⟨r.limit,used r.items,r.base⟩ ∧
    r.base = Quote.child q.coin.parent ∧ used r.items ≤ r.limit ∧
    fees r.items = tips r r.items + burned r r.items ∧
    u.coin.state.pool.incoming = q.coin.state.pool.incoming + income r.items ∧
    u.coin.state.pool.outgoing = q.coin.state.pool.outgoing + exits r.items ∧
    u.coin.state.retired = q.coin.state.retired + (burned r r.items + lost r.items) := by
  obtain ⟨hdr,t,visit,rfl⟩ := formed yes
  have post := effect valid hdr visit
  exact ⟨rfl,hdr.2.2.2.trans (Quote.childAgreement hdr.2.2.1.1).symm,
    post.inRange,post.split,post.incoming,post.outgoing,post.retired⟩

#print axioms nothing
#print axioms Effect.cons
#print axioms effect
#print axioms ordered
#print axioms prefixEffect
#print axioms totals

end Ghost.DataFlow
