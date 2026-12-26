import MixedPrice
import MixedRead

namespace Ghost.DataFlow

open Ghost.Opening (Holder)
open Ghost.PrivateSettlement (Job)

def attempts (who : Holder) (a : Item) : List Nat :=
  match a.cash with
  | .commit source seq _ _ _ => if who = source then [seq] else []
  | _ => []

def byPayer (who : Holder) (rs : List Block) :=
  rs.flatMap (fun r => r.items.flatMap (attempts who))

variable {xs : List Holder} {p q u : Ledger} {room : Nat} {a : Item} {r : Block}
    {as : List Item} {rs : List Block} {parent : Quote.Parent}

theorem nonceOne (who : Holder) (yes : one xs p q r room a = some u) :
    List.range (u.coin.nonces who) = List.range (q.coin.nonces who) ++ attempts who a := by
  have ok := (taken yes).1.2
  rw [(taken yes).2.2.2,claimed]
  simp only [attempts]
  generalize a.cash = j at ok ⊢
  cases j with
  | quiet | reveal _ => simp [PrivateSettlement.nextNonce]
  | commit payer n label offer usage =>
    have eq := ok.2.1
    by_cases h : who = payer
    · subst who
      simp [PrivateSettlement.nextNonce,eq,List.range_succ]
    · simp [PrivateSettlement.nextNonce,h]

theorem nonceBatch (who : Holder) (yes : many xs p r q room as = some u) :
    List.range (u.coin.nonces who) =
      List.range (q.coin.nonces who) ++ as.flatMap (attempts who) := by
  induction as generalizing q room with
  | nil => cases yes; simp
  | cons a as ih =>
    rw [many] at yes
    cases h : one xs p q r room a with
    | none => simp [h] at yes
    | some v =>
      rw [h,Option.bind_some] at yes
      rw [ih yes,nonceOne who h,List.append_assoc,List.flatMap_cons]

theorem nonceHistory (who : Holder) (yes : run xs q rs = some u) :
    List.range (u.coin.nonces who) = List.range (q.coin.nonces who) ++ byPayer who rs := by
  induction rs generalizing q with
  | nil => cases yes; simp [byPayer]
  | cons r rs ih =>
    rw [run] at yes
    cases h : step xs q r with
    | none => simp [h] at yes
    | some v =>
      rw [h,Option.bind_some] at yes
      obtain ⟨_,w,entered,rfl⟩ := formed h
      rw [ih yes]
      simp only [finish,nonceBatch who entered,List.append_assoc,byPayer,List.flatMap_cons]

theorem exactlyOnce (who : Holder) (yes : run xs (initial parent) rs = some u) :
    (byPayer who rs).Nodup ∧ (byPayer who rs).length = u.coin.nonces who ∧
    ∀ n, n ∈ byPayer who rs ↔ n < u.coin.nonces who := by
  have eq : byPayer who rs = List.range (u.coin.nonces who) := (nonceHistory who yes).symm
  rw [eq]
  exact ⟨List.nodup_range,List.length_range,fun _ => List.mem_range⟩

theorem unchangedAfterReward (who : Holder) (r : Block) (q : Ledger) :
    (finish r q).coin.nonces who = q.coin.nonces who := rfl

theorem nextAvailable (yes : one xs p q r room a = some u) (who : Holder)
    (below : q.coin.nonces who < 2^64) : u.coin.nonces who < 2^64 := by
  have ok := (taken yes).1.2
  rw [(taken yes).2.2.2,claimed]
  generalize a.cash = j at ok ⊢
  cases j with
  | quiet | reveal _ => exact below
  | commit payer n label offer usage =>
    obtain ⟨_,eq,limit,_⟩ := ok
    by_cases h : who = payer
    · subst who; simpa [eq,PrivateSettlement.nextNonce] using limit
    · simpa [h,PrivateSettlement.nextNonce] using below

theorem everyBatch (yes : many xs p r q room as = some u) (who : Holder)
    (below : q.coin.nonces who < 2^64) : u.coin.nonces who < 2^64 := by
  induction as generalizing q room with
  | nil => cases yes; exact below
  | cons a as ih =>
    rw [many] at yes
    cases h : one xs p q r room a with
    | none => simp [h] at yes
    | some v =>
      rw [h,Option.bind_some] at yes
      exact ih yes (nextAvailable h who below)

theorem noWrap (yes : run xs q rs = some u) (who : Holder)
    (below : q.coin.nonces who < 2^64) : u.coin.nonces who < 2^64 := by
  induction rs generalizing q with
  | nil => cases yes; exact below
  | cons r rs ih =>
    rw [run] at yes
    cases h : step xs q r with
    | none => simp [h] at yes
    | some v =>
      rw [h,Option.bind_some] at yes
      obtain ⟨_,t,enter,rfl⟩ := formed h
      exact ih yes (everyBatch enter who below)

#print axioms nonceOne
#print axioms nonceBatch
#print axioms nonceHistory
#print axioms exactlyOnce
#print axioms unchangedAfterReward
#print axioms nextAvailable
#print axioms everyBatch
#print axioms noWrap

end Ghost.DataFlow
