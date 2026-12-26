import MixedItem

namespace Ghost.DataFlow

open Ghost.Opening (Holder nodeReserve)
open Ghost.ValueFlow (Op metered nodeDataIn nodeDataOut)
open Ghost.NoteStock (Book)

def writes (r : Block) : Item → List Op
  | .coin j => PrivateSettlement.writes r.miner r.base j
  | .store who _ _ o u => metered who r.miner o u (nodeDataIn who)
  | .close c => nodeDataOut r.miner (c.tip r.base)

def account (r : Block) (s : Supply.State) : Item → Supply.State
  | .close c => Supply.hiddenFee s r.miner nodeReserve (c.tip r.base)
      (c.burn r.base + c.forfeit)
  | a => PrivateSettlement.applyJob r.miner r.base s a.cash

def claimed (r : Block) (q : Ledger) (a : Item) (coins files : Book) : Ledger :=
  ⟨{ q.coin with
       book := coins
       state := account r q.coin.state a
       nonces := PrivateSettlement.nextNonce q.coin.nonces a.cash }, files⟩

def one (xs : List Holder) (p q : Ledger) (r : Block) (room : Nat) (a : Item) : Option Ledger :=
  if admits xs p q r room a then
    (NoteStock.edit q.coin.book a.coinMove).bind fun coins =>
      (update q.files a.fileMove).map (claimed r q a coins)
  else none

def many (xs : List Holder) (p : Ledger) (r : Block) : Ledger → Nat → List Item → Option Ledger
  | q, _, [] => some q
  | q, room, a :: as =>
    (one xs p q r room a).bind fun u => many xs p r u (room - a.gas) as

def used (as : List Item) := (as.map Item.gas).sum

def finish (r : Block) (q : Ledger) : Ledger :=
  ⟨{ q.coin with
       state := Supply.payMiner q.coin.state r.miner
         (Emission.implementation .fast q.coin.bases.length)
       parent := ⟨r.limit,used r.items,r.base⟩
       bases := q.coin.bases ++ [r.base] }, q.files⟩

def step (xs : List Holder) (q : Ledger) (r : Block) : Option Ledger :=
  if fits xs q r then (many xs q r q r.limit r.items).map (finish r) else none

def run (xs : List Holder) : Ledger → List Block → Option Ledger
  | q, [] => some q
  | q, r :: rs => (step xs q r).bind fun u => run xs u rs

variable {xs : List Holder} {p q u : Ledger} {room : Nat} {a : Item} {r : Block}

theorem taken (yes : one xs p q r room a = some u) :
    admits xs p q r room a ∧ NoteStock.edit q.coin.book a.coinMove = some u.coin.book ∧
    update q.files a.fileMove = some u.files ∧ u = claimed r q a u.coin.book u.files := by
  rw [one] at yes
  split at yes
  next ok =>
    cases pick : NoteStock.edit q.coin.book a.coinMove with
    | none => simp [pick] at yes
    | some b =>
      rw [pick,Option.bind_some] at yes
      cases moved : update q.files a.fileMove with
      | none => simp [moved] at yes
      | some c =>
        rw [moved,Option.map_some] at yes
        cases yes
        exact ⟨ok,rfl,rfl,rfl⟩
  · contradiction

theorem formed (yes : step xs q r = some u) :
    fits xs q r ∧ ∃ v, many xs q r q r.limit r.items = some v ∧ u = finish r v := by
  rw [step] at yes
  split at yes
  next ok =>
    cases h : many xs q r q r.limit r.items with
    | none => simp [h] at yes
    | some t => rw [h,Option.map_some] at yes; exact ⟨ok,t,rfl,(Option.some.inj yes).symm⟩
  · contradiction

theorem compose (xs : List Holder) (q : Ledger) (rs ts : List Block) :
    run xs q (rs ++ ts) = (run xs q rs).bind fun u => run xs u ts := by
  induction rs generalizing q with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,run,Option.bind_assoc]
    cases step xs q r with
    | none => rfl
    | some u => exact ih u

#print axioms taken
#print axioms formed
#print axioms compose

end Ghost.DataFlow
