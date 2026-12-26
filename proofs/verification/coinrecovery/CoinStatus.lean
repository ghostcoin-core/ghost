import CoinMatches
import CoinMarkers

namespace Ghost.CoinRecovery

structure Anchor where
  height : Nat
  root : Nat
  deriving DecidableEq

-- The caller supplies at most one current candidate. An earlier tree has
-- a final root, which rules out any use of that current candidate.
def choose (tip leaf : Nat) (current final : Option Anchor) : Option Anchor :=
  if tip < 2 then none
  else (final.or current).filter (fun a => decide (leaf ≤ a.height ∧ a.height ≤ tip - 2))

theorem chooseIff (tip leaf : Nat) (current final : Option Anchor) (a : Anchor) :
    choose tip leaf current final = some a ↔
    (final = some a ∨ (final = none ∧ current = some a)) ∧
      leaf ≤ a.height ∧ a.height + 2 ≤ tip := by
  unfold choose
  split
  · simp
    omega
  · cases final <;> simp [Option.filter_eq_some_iff] <;>
      first | omega | (intro _; omega)

theorem finalOnly (tip leaf : Nat) (current : Option Anchor) (a : Anchor)
    (bad : a.height < leaf ∨ tip < a.height + 2) :
    choose tip leaf current (some a) = none := by
  cases e : choose tip leaf current (some a) with
  | none => rfl
  | some b =>
    have info := (chooseIff _ _ _ _ _).mp e
    simp at info
    obtain ⟨rfl,_,_⟩ := info
    omega

inductive Status where
  | spent | empty | waiting | settled (atRoot : Anchor)
  deriving DecidableEq

structure View where
  log : Ledger
  tip : Nat
  current : Option Anchor
  earlier : List Anchor
  deriving DecidableEq

def status (v : View) (c : Coin) : Status :=
  if spent v.log c.marker then .spent
  else if c.amount = 0 then .empty
  else match choose v.tip c.height v.current v.earlier[c.tree]? with
    | some a => .settled a
    | none => .waiting

theorem spentIff (v : View) (c : Coin) :
    status v c = .spent ↔ c.marker ≠ 0 ∧ ∃ p, (c.marker,p) ∈ v.log := by
  rw [← spendIff]
  cases h : spent v.log c.marker <;>
    cases e : choose v.tip c.height v.current v.earlier[c.tree]? <;>
      by_cases z : c.amount = 0 <;> simp [status,h,e,z]

theorem zeroIff (v : View) (c : Coin) :
    status v c = .empty ↔ spent v.log c.marker = false ∧ c.amount = 0 := by
  cases h : spent v.log c.marker <;>
    cases e : choose v.tip c.height v.current v.earlier[c.tree]? <;>
      by_cases z : c.amount = 0 <;> simp [status,h,e,z]

theorem waitingIff (v : View) (c : Coin) :
    status v c = .waiting ↔ spent v.log c.marker = false ∧ c.amount ≠ 0 ∧
      choose v.tip c.height v.current v.earlier[c.tree]? = none := by
  cases h : spent v.log c.marker <;>
    cases e : choose v.tip c.height v.current v.earlier[c.tree]? <;>
      by_cases z : c.amount = 0 <;> simp [status,h,e,z]

theorem settledIff (v : View) (c : Coin) (a : Anchor) :
    status v c = .settled a ↔ spent v.log c.marker = false ∧ c.amount ≠ 0 ∧
      choose v.tip c.height v.current v.earlier[c.tree]? = some a := by
  cases h : spent v.log c.marker <;>
    cases e : choose v.tip c.height v.current v.earlier[c.tree]? <;>
      by_cases z : c.amount = 0 <;> simp [status,h,e,z]

theorem laterSpend (v : View) (c : Coin) (tail : Ledger)
    (hit : spent tail c.marker = true) :
    status { v with log := v.log ++ tail } c = .spent := by
  simp [status,spendThroughTip,hit]

structure Context where
  network : Nat
  tipHash : Nat
  chainID : Nat
  deriving DecidableEq

def pathAfter (s : Status) (path : Option Nat) :=
  match s with
  | .settled _ => path
  | _ => none

def statusAt (saved requested : Context) (s : Status) : Option Status :=
  if requested = saved then some s else none

-- The outer none is WrongContext. The inner none is a successful query
-- with no usable input. The path value is an opaque witness token.
def ownedAt (saved requested : Context) (s : Status) (path : Option Nat) :
    Option (Option (Anchor × Nat)) :=
  (statusAt saved requested s).map fun checked =>
    match checked, pathAfter s path with
    | .settled a, some p => some (a,p)
    | _, _ => none

theorem exactContext (saved requested : Context) (s : Status) :
    statusAt saved requested s = some s ↔
    requested.network = saved.network ∧ requested.tipHash = saved.tipHash ∧
      requested.chainID = saved.chainID := by
  cases saved; cases requested
  simp [statusAt]

theorem wrongContext (saved requested : Context) (s : Status) (path : Option Nat)
    (ne : requested ≠ saved) :
    statusAt saved requested s = none ∧ ownedAt saved requested s path = none := by
  simp [ownedAt,statusAt,ne]

theorem ownedIff (saved requested : Context) (s : Status) (path : Option Nat)
    (a : Anchor) (p : Nat) :
    ownedAt saved requested s path = some (some (a,p)) ↔
    requested = saved ∧ s = .settled a ∧ path = some p := by
  by_cases eq : requested = saved <;> cases s <;> cases path <;>
    simp [ownedAt,statusAt,pathAfter,eq]

theorem ownedEvidence {saved requested : Context} {v : View} {c : Coin}
    {path : Option Nat} {a : Anchor} {p : Nat}
    (ok : ownedAt saved requested (status v c) path = some (some (a,p))) :
    requested = saved ∧ path = some p ∧ spent v.log c.marker = false ∧ c.amount ≠ 0 ∧
      (v.earlier[c.tree]? = some a ∨ (v.earlier[c.tree]? = none ∧ v.current = some a)) ∧
      c.height ≤ a.height ∧ a.height + 2 ≤ v.tip := by
  rw [ownedIff,settledIff,chooseIff] at ok
  exact ⟨ok.1,ok.2.2,ok.2.1⟩

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.chooseIff
#print axioms Ghost.CoinRecovery.finalOnly
#print axioms Ghost.CoinRecovery.spentIff
#print axioms Ghost.CoinRecovery.zeroIff
#print axioms Ghost.CoinRecovery.waitingIff
#print axioms Ghost.CoinRecovery.settledIff
#print axioms Ghost.CoinRecovery.laterSpend
#print axioms Ghost.CoinRecovery.exactContext
#print axioms Ghost.CoinRecovery.wrongContext
#print axioms Ghost.CoinRecovery.ownedIff
#print axioms Ghost.CoinRecovery.ownedEvidence
