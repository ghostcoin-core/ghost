import CheckedPages

namespace Ghost.Display

/-- Labels refer to complete authenticated objects, never to a shortened
    display string. The three roots are the coin, lookup and spent roots. -/
structure CoinHeader where
  id : Nat
  parent : Nat
  height : Nat
  roots : Nat × Nat × Nat
  receipts : Nat
  deriving DecidableEq

structure CoinEvent where
  appended : AppendRecord
  marker : Option Nat
  deriving DecidableEq

/-- The digest maps model binding after decoding and verification.
    They are mathematical functions, not additional network queries. -/
structure CoinEvidence where
  header : Nat → CoinHeader
  entries : Nat → List CoinEvent
  initial : Nat × Nat × Nat
  markerRoot : List CoinEvent → Nat

def linkedCoin (e : CoinEvidence) (a b : CoinHeader) : Bool :=
  decide (a.id = b.parent ∧ a.height + 1 = b.height ∧ e.header a.id = a)

def parents (e : CoinEvidence) : Nat → CoinHeader → CoinHeader
  | 0, h => h
  | n+1, h => parents e n (e.header h.parent)

def checkParents (e : CoinEvidence) (h : CoinHeader) :
    List CoinHeader → Option CoinHeader
  | [] => some h
  | a :: more => if linkedCoin e a h then checkParents e a more else none

private theorem distance {e : CoinEvidence} {h a : CoinHeader} {xs : List CoinHeader}
    (ok : checkParents e h xs = some a) :
    a.height + xs.length = h.height ∧ parents e xs.length h = a := by
  induction xs generalizing h with
  | nil =>
    simp [checkParents] at ok
    subst h
    simp [parents]
  | cons b bs ih =>
    simp only [checkParents, linkedCoin, decide_eq_true_eq] at ok
    split at ok
    · rename_i step
      obtain ⟨key, height, verified⟩ := step
      obtain ⟨d, determined⟩ := ih ok
      rw [List.length_cons, parents, ← key, verified]
      exact ⟨by omega, determined⟩
    · contradiction

def earlierCoins (e : CoinEvidence) (start : CoinHeader) (pages : List (List CoinHeader)) :=
  if pages.all (fun xs => decide (0 < xs.length ∧ xs.length ≤ 256))
  then checkParents e start pages.flatten else none

/-- Two successful walks from the same checked start to the same height
    must have consumed the same number of headers and obtained the same
    complete header, even with different batch sizes and different sources. -/
theorem uniqueCoinAncestor {e : CoinEvidence} {start a b : CoinHeader}
    {left right : List (List CoinHeader)}
    (l : earlierCoins e start left = some a)
    (r : earlierCoins e start right = some b) (equal : a.height = b.height) :
    left.flatten.length = right.flatten.length ∧ a = b ∧
    a.height + left.flatten.length = start.height := by
  unfold earlierCoins at l r
  split at l <;> try contradiction
  split at r <;> try contradiction
  obtain ⟨dl, act⟩ := distance l
  obtain ⟨dr, other⟩ := distance r
  have same : left.flatten.length = right.flatten.length := by omega
  rw [same] at act
  exact ⟨same, act.symm.trans other, dl⟩

/-- Only checked receipts enter the fold. Each marker is paired with
    the tree and position of its own append, before checking that block's
    spent root. A mismatch at any intermediate block stops the scan. -/
def extendCoins (e : CoinEvidence) (here : CoinHeader) (prior : List CoinEvent) :
    List CoinHeader → Option (CoinHeader × List CoinEvent)
  | [] => some (here, prior)
  | h :: more =>
    let next := prior ++ e.entries h.receipts
    if linkedCoin e here h && decide (e.markerRoot next = h.roots.2.2)
    then extendCoins e h next more else none

def restoreCoins (e : CoinEvidence) (anchor : CoinHeader) (hs : List CoinHeader) :=
  if anchor.roots = e.initial ∧ e.markerRoot (e.entries anchor.receipts) = anchor.roots.2.2
  then extendCoins e anchor (e.entries anchor.receipts) hs
  else none

/-- Valid-chain assumptions for cumulative coin history. In particular
    all three initial roots together identify an empty history, including
    the block at the boundary. The complete note, salt and marker come
    from the receipt commitment rather than the coin root alone. -/
structure ValidCoins (e : CoinEvidence) (onChain : CoinHeader → Prop)
    (history : CoinHeader → List CoinEvent) : Prop where
  empty : ∀ h, onChain h → h.roots = e.initial → history h = []
  block : ∀ h, onChain h → history h = [] → e.entries h.receipts = []
  step : ∀ h, onChain h → 0 < h.height → onChain (e.header h.parent) ∧
    history h = history (e.header h.parent) ++ e.entries h.receipts

/-- Under these assumptions, omitting the prefix at a proved empty
    boundary gives exactly the selected tip's complete coin history.
    Every retained block, even an intermediate one before a rollover,
    has its marker root checked against the history at that height. -/
theorem receiptHistory {e : CoinEvidence} {history : CoinHeader → List CoinEvent}
    {onChain : CoinHeader → Prop} (valid : ValidCoins e onChain history)
    {anchor tip : CoinHeader} {hs : List CoinHeader} {out : List CoinEvent}
    (trusted : onChain tip) (ok : restoreCoins e anchor hs = some (tip, out)) :
    out = history tip ∧
    ∀ h ∈ anchor :: hs, onChain h ∧ e.markerRoot (history h) = h.roots.2.2 := by
  have extend {first : CoinHeader} {xs : List CoinHeader} {prior : List CoinEvent}
      (step : extendCoins e first prior xs = some (tip, out)) :
      onChain first ∧ (prior = history first → out = history tip ∧
        ∀ h ∈ xs, onChain h ∧ e.markerRoot (history h) = h.roots.2.2) := by
    induction xs generalizing first prior with
    | nil =>
      simp [extendCoins] at step
      obtain ⟨rfl, rfl⟩ := step
      exact ⟨trusted, fun h => ⟨h, by simp⟩⟩
    | cons x xs ih =>
      simp only [extendCoins, linkedCoin, Bool.and_eq_true, decide_eq_true_eq] at step
      split at step
      · rename_i accepted
        obtain ⟨⟨key, height, verified⟩, root⟩ := accepted
        obtain ⟨selected, rest⟩ := ih step
        obtain ⟨parent, next⟩ := valid.step x selected (by omega)
        rw [← key, verified] at parent next
        refine ⟨parent, ?_⟩
        intro eq
        rw [eq, ← next] at root
        obtain ⟨result, later⟩ := rest (by rw [eq, next])
        exact ⟨result, by simpa using And.intro (And.intro selected root) later⟩
      · contradiction
  unfold restoreCoins at ok
  split at ok
  · rename_i initial
    obtain ⟨start, root⟩ := initial
    obtain ⟨selected, facts⟩ := extend ok
    have none := valid.empty anchor selected start
    have seen : e.entries anchor.receipts = history anchor :=
      (valid.block anchor selected none).trans none.symm
    rw [seen] at root
    obtain ⟨result, rest⟩ := facts seen
    exact ⟨result, by simpa using And.intro (And.intro selected root) rest⟩
  · contradiction

end Ghost.Display

#print axioms Ghost.Display.uniqueCoinAncestor
#print axioms Ghost.Display.receiptHistory
