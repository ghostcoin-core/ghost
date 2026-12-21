import PinnedInput
import Branch
import Accounting

namespace Ghost.Retry

open Ghost.Opening

-- A checked restore and the prover must agree on which opening the key,
-- chain and locator identify. The locator by itself has no authority.
abbrev Identify := Coin → Input

def corresponding (identify : Identify) (out : Nat) (ts : List Ticket) (u : Use) : Bool :=
  ts.any (fun t => decide (u.input = identify t.coin) && u.packet.out == out && u.packet.fee == t.fee)

def attributable (identify : Identify) (out : Nat) (pin : Option Coin) (ts : List Ticket)
    (wins : List Use) :=
  wins.filter (corresponding identify out (prepared out pin ts))

variable {id : Identify} {pin : Option Coin} {ts : List Ticket} {o : Nat}
  {K : Hash} {v w : View} {s : Ghost.Spend.Store} {u : Use} {coin : Coin}

theorem hasAttempt {wins : List Use} (inList : u ∈ attributable id o pin ts wins) :
    u ∈ wins ∧ ∃ t ∈ prepared o pin ts,
      u.input = id t.coin ∧ u.packet.out = o ∧ u.packet.fee = t.fee := by
  simpa [attributable,corresponding,and_assoc] using inList

theorem restricted (fixed : ∀ t ∈ prepared o pin ts, t.coin = coin) (wins : List Use) :
    attributable id o pin ts wins =
      attributable id o pin ts (uses (id coin) wins) := by
  induction wins with
  | nil => rfl
  | cons x xs ih =>
    have included : corresponding id o (prepared o pin ts) x = true → x.input = id coin := by
      intro hit
      simp only [corresponding,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
      obtain ⟨t,mem,⟨a,_⟩,_⟩ := hit
      rwa [fixed t mem] at a
    unfold attributable uses at *
    rw [List.filter_cons,List.filter_cons (p := fun (u : Use) => decide (u.input = id coin))]
    by_cases same : x.input = id coin
    · rw [if_pos (decide_eq_true same), List.filter_cons,ih]
    · have missed : corresponding id o (prepared o pin ts) x = false :=
        Bool.eq_false_iff.mpr (fun h => same (included h))
      simp [same,missed,ih]

theorem selectedOnce (verified : Checked K v) (steps : Replacements K v w)
    (stable : ∀ c, Stable ((id c).slot K) s (events w.blocks)) :
    (attributable id o pin ts (w.result s).2).length ≤ 1 := by
  obtain ⟨c,fixed⟩ := oneLocator o pin ts
  have b := oneAfterReorg verified steps (id c) (stable c)
  rw [restricted (coin := c) (fun t mem => (fixed t mem).1)]
  exact Nat.le_trans (List.length_filter_le _ _) (by omega)

theorem selectedCost (verified : Checked K v) (steps : Replacements K v w)
    (stable : Stable ((id coin).slot K) s (events w.blocks))
    (reported : (id coin).value = coin.amount) (o : Nat) (ts : List Ticket) :
    let wins := attributable id o (some coin) ts (w.result s).2
    (wins.map Use.gross).sum ≤ coin.amount ∧
    (wins.map (fun x => x.packet.out)).sum ≤ o ∧
    (s ((id coin).slot K) ≠ 0 → wins = []) := by
  dsimp only
  have fixed : ∀ t ∈ prepared o (some coin) ts, t.coin = coin :=
    fun _ h => (pinned h).1
  have b := oneAfterReorg verified steps (id coin) (stable)
  have short : (attributable id o (some coin) ts (w.result s).2).length ≤ 1 := by
    rw [restricted fixed]
    exact Nat.le_trans (List.length_filter_le _ _) (by omega)
  have sound := supportedSound (checkedAlways verified steps).prior
  cases eq : attributable id o (some coin) ts (w.result s).2 with
  | nil => simp
  | cons x xs =>
    have hit : x ∈ attributable id o (some coin) ts (w.result s).2 := by
      rw [eq]; exact List.mem_cons_self
    obtain ⟨mem,t,accepted,link,out,_⟩ := hasAttempt hit
    rw [fixed t accepted] at link
    have gross := (budget (verifiedWin sound mem)).1
    rw [link,reported] at gross
    have absent : s ((id coin).slot K) = 0 := by
      by_cases taken : s ((id coin).slot K) = 0
      · exact taken
      have contradictionAt := previouslyUsed (id coin) sound stable taken
      have use : x ∈ uses (id coin) (w.result s).2 := memUses.mpr ⟨mem,link⟩
      unfold View.result at use
      rw [contradictionAt] at use
      contradiction
    rw [eq,List.length_cons] at short
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty,gross,out,absent]

end Ghost.Retry

#print axioms Ghost.Retry.hasAttempt
#print axioms Ghost.Retry.restricted
#print axioms Ghost.Retry.selectedOnce
#print axioms Ghost.Retry.selectedCost
