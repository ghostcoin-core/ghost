import PoolLayout

namespace Ghost.TxPool

/-- Sum a `Nat` metric over a list. -/
def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumBy f xs

theorem sumBy_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumBy f (xs ++ ys) = sumBy f xs + sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp [sumBy, ih, Nat.add_assoc]

theorem sumBy_filter_le {α : Type} (f : α → Nat) (p : α → Bool) (xs : List α) :
    sumBy f (xs.filter p) ≤ sumBy f xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih =>
    cases hp : p x <;> simp [List.filter, hp, sumBy] <;> omega

theorem length_filter_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [List.filter, hp] <;> omega

/-! ### Part 1: Bundle gas capacity (`types.GhostBundleGas`, `types.GhostBundleGasCapacity`) -/

def bundleGas (count : Nat) : Nat :=
  if count = 0 then 0 else ghostRevealGas + (count - 1) * ghostBundlePerRevealGas

def bundleGasCapacity (gasLimit : Nat) : Nat :=
  if gasLimit < ghostRevealGas then 0
  else Nat.min (1 + (gasLimit - ghostRevealGas) / ghostBundlePerRevealGas) ghostBundleMaxReveals

theorem bundleGasMonotone {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    bundleGas a ≤ bundleGas b := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  simp only [bundleGas, ha0, hb0, ↓reduceIte]
  have hsub : a - 1 ≤ b - 1 := by omega
  have hmul : (a - 1) * ghostBundlePerRevealGas ≤ (b - 1) * ghostBundlePerRevealGas :=
    Nat.mul_le_mul_right ghostBundlePerRevealGas hsub
  omega

theorem bundleGasCapacitySound (gasLimit count : Nat) (hc : 1 ≤ count) :
    count ≤ bundleGasCapacity gasLimit ↔
      (bundleGas count ≤ gasLimit ∧ count ≤ ghostBundleMaxReveals) := by
  have hc0 : count ≠ 0 := by omega
  have hper : 0 < ghostBundlePerRevealGas := by decide
  unfold bundleGasCapacity bundleGas
  simp only [hc0, ↓reduceIte]
  by_cases hlt : gasLimit < ghostRevealGas
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h; omega
    · intro ⟨hgas, _⟩; omega
  · simp only [hlt, ↓reduceIte]
    rw [Nat.le_min]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hdiv : count - 1 ≤ (gasLimit - ghostRevealGas) / ghostBundlePerRevealGas := by omega
      have hmul := (Nat.le_div_iff_mul_le hper).mp hdiv
      omega
    · intro ⟨hgas, hmax⟩
      refine ⟨?_, hmax⟩
      have hmul : (count - 1) * ghostBundlePerRevealGas ≤ gasLimit - ghostRevealGas := by omega
      have hdiv := (Nat.le_div_iff_mul_le hper).mpr hmul
      omega

theorem maxBlockBundleCapacity :
    bundleGasCapacity maxBlockGasLimit = 31 ∧
    bundleGas 31 ≤ maxBlockGasLimit ∧
    maxBlockGasLimit < bundleGas 32 := by
  decide

/-! ### Part 2: GhostPool multi-class bounded state & arbitrary op sequences -/

structure RevealItem where
  hash : Nat
  size : Nat
  peer : Nat
deriving DecidableEq, Repr

structure ActionItem where
  hash : Nat
  size : Nat
  peer : Nat
deriving DecidableEq, Repr

structure BundleItem where
  hash : Nat
  count : Nat
  size : Nat
  peer : Nat
deriving DecidableEq, Repr

def bundleEnvelopeSize (count : Nat) : Nat :=
  1 + ghostBundleFixedSize + count * ghostBundleBodySize

def maxBundleEnvelopeSize : Nat :=
  bundleEnvelopeSize ghostBundleMaxReveals

structure GhostPoolState where
  headGasLimit : Nat
  reveals : List RevealItem
  revealBytes : Nat
  actions : List ActionItem
  actionBytes : Nat
  bundles : List BundleItem
deriving DecidableEq, Repr

def ghostPoolInit (gasLimit : Nat) : GhostPoolState :=
  ⟨gasLimit, [], 0, [], 0, []⟩

def peerHeldCount (s : GhostPoolState) (peer : Nat) : Nat :=
  (s.reveals.filter (·.peer == peer)).length +
  (s.actions.filter (·.peer == peer)).length +
  (s.bundles.filter (·.peer == peer)).length

def peerHeldBytes (s : GhostPoolState) (peer : Nat) : Nat :=
  sumBy (·.size) (s.reveals.filter (·.peer == peer)) +
  sumBy (·.size) (s.actions.filter (·.peer == peer)) +
  sumBy (·.size) (s.bundles.filter (·.peer == peer))

def peerCanAdmit (s : GhostPoolState) (peer size : Nat) (isLocal : Bool) : Bool :=
  isLocal || (peerHeldCount s peer < peerMaxHeld && peerHeldBytes s peer + size ≤ peerMaxHeldBytes)

inductive GhostPoolOp where
  | admitReveal (item : RevealItem) (isLocal : Bool)
  | admitAction (item : ActionItem) (isLocal : Bool)
  | admitBundle (item : BundleItem) (isLocal : Bool)
  | removeHash (hash : Nat)
  | resetBlock (newGasLimit : Nat) (keepReveal : RevealItem → Bool)
      (keepAction : ActionItem → Bool) (keepBundle : BundleItem → Bool)

def ghostPoolStep (s : GhostPoolState) : GhostPoolOp → GhostPoolState
  | .admitReveal item isLocal =>
    let peerOk := peerCanAdmit s item.peer item.size isLocal
    if s.reveals.length < maxReveals && s.revealBytes + item.size ≤ maxBytes &&
        item.size ≤ ghostPolicyRevealEnvelopeSize && peerOk then
      { s with reveals := item :: s.reveals, revealBytes := s.revealBytes + item.size }
    else s
  | .admitAction item isLocal =>
    let peerOk := peerCanAdmit s item.peer item.size isLocal
    if s.actions.length < maxActions && s.actionBytes + item.size ≤ maxActionBytes &&
        item.size ≤ ghostPolicyActionEnvelopeSize && peerOk then
      { s with actions := item :: s.actions, actionBytes := s.actionBytes + item.size }
    else s
  | .admitBundle item isLocal =>
    let peerOk := peerCanAdmit s item.peer item.size isLocal
    if s.bundles.length < maxBundles &&
        1 ≤ item.count && item.count ≤ bundleGasCapacity s.headGasLimit &&
        item.size = bundleEnvelopeSize item.count && peerOk then
      { s with bundles := item :: s.bundles }
    else s
  | .removeHash h =>
    let r' := s.reveals.filter (fun x => x.hash != h)
    let a' := s.actions.filter (fun x => x.hash != h)
    let b' := s.bundles.filter (fun x => x.hash != h)
    { s with
      reveals := r', revealBytes := sumBy (·.size) r',
      actions := a', actionBytes := sumBy (·.size) a',
      bundles := b' }
  | .resetBlock newGas keepR keepA keepB =>
    let r' := s.reveals.filter keepR
    let a' := s.actions.filter keepA
    let b' := s.bundles.filter (fun x => keepB x && decide (bundleGas x.count ≤ newGas))
    { headGasLimit := newGas,
      reveals := r', revealBytes := sumBy (·.size) r',
      actions := a', actionBytes := sumBy (·.size) a',
      bundles := b' }

-- Two large bundles leave room for only one policy reveal from the same peer.
example :
    let s := ghostPoolStep (ghostPoolInit 30000000)
      (.admitBundle ⟨1, 31, bundleEnvelopeSize 31, 7⟩ false)
    let s := ghostPoolStep s (.admitBundle ⟨2, 31, bundleEnvelopeSize 31, 7⟩ false)
    let s := ghostPoolStep s (.admitReveal ⟨3, ghostPolicyRevealEnvelopeSize, 7⟩ false)
    let item : RevealItem := ⟨4, ghostPolicyRevealEnvelopeSize, 7⟩
    peerHeldCount s 7 = 3 ∧
    (ghostPoolStep s (.admitReveal item false)).reveals.length = 1 ∧
    (ghostPoolStep s (.admitReveal item true)).reveals.length = 2 := by decide

def GhostPoolInv (s : GhostPoolState) : Prop :=
  s.reveals.length ≤ maxReveals ∧
  s.revealBytes = sumBy (·.size) s.reveals ∧
  s.revealBytes ≤ maxBytes ∧
  s.actions.length ≤ maxActions ∧
  s.actionBytes = sumBy (·.size) s.actions ∧
  s.actionBytes ≤ maxActionBytes ∧
  s.bundles.length ≤ maxBundles ∧
  (∀ b ∈ s.bundles, 1 ≤ b.count ∧ b.count ≤ ghostBundleMaxReveals ∧
    bundleGas b.count ≤ s.headGasLimit ∧ b.size = bundleEnvelopeSize b.count)

theorem ghostPoolInitInv (g : Nat) : GhostPoolInv (ghostPoolInit g) := by
  simp [GhostPoolInv, ghostPoolInit, sumBy]

theorem ghostPoolStepInv (s : GhostPoolState) (inv : GhostPoolInv s) (op : GhostPoolOp) :
    GhostPoolInv (ghostPoolStep s op) := by
  rcases inv with ⟨hrl, hrsum, hrb, hal, hasum, hab, hbl, hball⟩
  cases op with
  | admitReveal item isLocal =>
    unfold ghostPoolStep
    dsimp only
    split
    · rename_i cond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
      rcases cond with ⟨⟨⟨h1, h2⟩, _⟩, _⟩
      refine ⟨by simp; omega, by simp [sumBy, hrsum, Nat.add_comm], h2, hal, hasum, hab, hbl, hball⟩
    · exact ⟨hrl, hrsum, hrb, hal, hasum, hab, hbl, hball⟩
  | admitAction item isLocal =>
    unfold ghostPoolStep
    dsimp only
    split
    · rename_i cond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
      rcases cond with ⟨⟨⟨h1, h2⟩, _⟩, _⟩
      refine ⟨hrl, hrsum, hrb, by simp; omega, by simp [sumBy, hasum, Nat.add_comm], h2, hbl, hball⟩
    · exact ⟨hrl, hrsum, hrb, hal, hasum, hab, hbl, hball⟩
  | admitBundle item isLocal =>
    unfold ghostPoolStep
    dsimp only
    split
    · rename_i cond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
      rcases cond with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩
      have ⟨hgas, hmax⟩ := (bundleGasCapacitySound s.headGasLimit item.count h2).mp h3
      refine ⟨hrl, hrsum, hrb, hal, hasum, hab, by simp; omega, ?_⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact ⟨h2, hmax, hgas, h4⟩
      · exact hball b hb'
    · exact ⟨hrl, hrsum, hrb, hal, hasum, hab, hbl, hball⟩
  | removeHash h =>
    unfold ghostPoolStep
    dsimp only
    refine ⟨?_, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · exact Nat.le_trans (length_filter_le _ _) hrl
    · exact Nat.le_trans (sumBy_filter_le _ _ _) (hrsum ▸ hrb)
    · exact Nat.le_trans (length_filter_le _ _) hal
    · exact Nat.le_trans (sumBy_filter_le _ _ _) (hasum ▸ hab)
    · exact Nat.le_trans (length_filter_le _ _) hbl
    · intro b hb
      exact hball b (List.mem_filter.mp hb).1
  | resetBlock newGas keepR keepA keepB =>
    unfold ghostPoolStep
    dsimp only
    refine ⟨?_, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · exact Nat.le_trans (length_filter_le _ _) hrl
    · exact Nat.le_trans (sumBy_filter_le _ _ _) (hrsum ▸ hrb)
    · exact Nat.le_trans (length_filter_le _ _) hal
    · exact Nat.le_trans (sumBy_filter_le _ _ _) (hasum ▸ hab)
    · exact Nat.le_trans (length_filter_le _ _) hbl
    · intro b hb
      rw [List.mem_filter] at hb
      rcases hb with ⟨hmem, hcond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have ⟨h1, h2, _, h4⟩ := hball b hmem
      exact ⟨h1, h2, hcond.2, h4⟩

theorem ghostPoolTraceInv (g : Nat) (ops : List GhostPoolOp) :
    GhostPoolInv (ops.foldl ghostPoolStep (ghostPoolInit g)) := by
  suffices ∀ s, GhostPoolInv s → GhostPoolInv (ops.foldl ghostPoolStep s) from
    this _ (ghostPoolInitInv g)
  induction ops with
  | nil => intro s hs; exact hs
  | cons op rest ih =>
    intro s hs
    exact ih _ (ghostPoolStepInv s hs op)

theorem sumBundleSizeBound (bs : List BundleItem)
    (h : ∀ b ∈ bs, b.count ≤ ghostBundleMaxReveals ∧ b.size = bundleEnvelopeSize b.count) :
    sumBy (·.size) bs ≤ bs.length * maxBundleEnvelopeSize := by
  induction bs with
  | nil => simp [sumBy]
  | cons b bs ih =>
    have hb := h b (by simp)
    have hrest := ih (fun x hx => h x (by simp [hx]))
    have hsz : b.size ≤ maxBundleEnvelopeSize := by
      rw [hb.2]
      unfold maxBundleEnvelopeSize bundleEnvelopeSize
      have hmul := Nat.mul_le_mul_right ghostBundleBodySize hb.1
      omega
    simp only [sumBy, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem ghostPoolMemoryBound (g : Nat) (ops : List GhostPoolOp) :
    let final := ops.foldl ghostPoolStep (ghostPoolInit g)
    final.reveals.length + final.actions.length + final.bundles.length ≤
      maxReveals + maxActions + maxBundles ∧
    final.revealBytes + final.actionBytes + sumBy (·.size) final.bundles ≤
      maxBytes + maxActionBytes + maxBundles * maxBundleEnvelopeSize := by
  have inv := ghostPoolTraceInv g ops
  rcases inv with ⟨hrl, _, hrb, hal, _, hab, hbl, hball⟩
  have hbsz := sumBundleSizeBound (ops.foldl ghostPoolStep (ghostPoolInit g)).bundles
    (fun b hb => let ⟨_, hmax, _, hsz⟩ := hball b hb; ⟨hmax, hsz⟩)
  have hbmul : (ops.foldl ghostPoolStep (ghostPoolInit g)).bundles.length * maxBundleEnvelopeSize ≤
      maxBundles * maxBundleEnvelopeSize :=
    Nat.mul_le_mul_right maxBundleEnvelopeSize hbl
  exact ⟨by omega, by omega⟩

/-! ### Part 3: LegacyPool slot capacity, exact price-bump replacement, and priority eviction -/

/-- Exact replacement bump condition from `core/txpool/legacypool/list.go`:
    both feeCap and tipCap must strictly exceed the old transaction AND meet
    the percentage threshold `old * (100 + bump) / 100`. -/
def priceBumpOk (bump oldFeeCap oldTipCap newFeeCap newTipCap : Nat) : Bool :=
  decide (oldFeeCap < newFeeCap) &&
  decide (oldTipCap < newTipCap) &&
  decide ((oldFeeCap * (100 + bump)) / 100 ≤ newFeeCap) &&
  decide ((oldTipCap * (100 + bump)) / 100 ≤ newTipCap)

theorem priceBumpStrictIncrease (bump oldF oldT newF newT : Nat)
    (h : priceBumpOk bump oldF oldT newF newT = true) :
    oldF < newF ∧ oldT < newT ∧
    (oldF * (100 + bump)) / 100 ≤ newF ∧
    (oldT * (100 + bump)) / 100 ≤ newT := by
  simp only [priceBumpOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem priceBumpRejectsEqual (bump f t : Nat) :
    priceBumpOk bump f t f t = false := by
  simp [priceBumpOk]

theorem priceBumpRejectsUnderpriced (bump oldF oldT newF newT : Nat)
    (h : newF < (oldF * (100 + bump)) / 100 ∨ newT < (oldT * (100 + bump)) / 100) :
    priceBumpOk bump oldF oldT newF newT = false := by
  rcases h with hf | ht
  · have hnf : ¬ ((oldF * (100 + bump)) / 100 ≤ newF) := by omega
    simp [priceBumpOk, hnf]
  · have hnt : ¬ ((oldT * (100 + bump)) / 100 ≤ newT) := by omega
    simp [priceBumpOk, hnt]

theorem priceBumpMonotone {b1 b2 oldF oldT newF newT : Nat} (hb : b1 ≤ b2)
    (h : priceBumpOk b2 oldF oldT newF newT = true) :
    priceBumpOk b1 oldF oldT newF newT = true := by
  have ⟨h1, h2, h3, h4⟩ := priceBumpStrictIncrease b2 oldF oldT newF newT h
  have hf : (oldF * (100 + b1)) / 100 ≤ (oldF * (100 + b2)) / 100 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left oldF (by omega))
  have ht : (oldT * (100 + b1)) / 100 ≤ (oldT * (100 + b2)) / 100 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left oldT (by omega))
  simp only [priceBumpOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨h1, h2⟩, Nat.le_trans hf h3⟩, Nat.le_trans ht h4⟩

/-- Account-pool transaction entry (`LegacyPool`). -/
structure AccountTx where
  hash : Nat
  sender : Nat
  nonce : Nat
  feeCap : Nat
  tipCap : Nat
  priority : Nat -- effective tip / fee ranking for eviction
  slots : Nat    -- `numSlots(tx) ≥ 1`
  isLocal : Bool
  isPending : Bool
  isProofTx : Bool
deriving DecidableEq, Repr

def AccountTx.key (tx : AccountTx) : Nat × Nat := (tx.sender, tx.nonce)

/-- Find the lowest-priority evictable remote transaction strictly below `incoming.priority`. -/
def canEvict (incoming : AccountTx) (e : AccountTx) : Bool :=
  !e.isLocal && decide (e.priority < incoming.priority) &&
    (incoming.isPending || !e.isPending)

def lowestEvictable (incoming : AccountTx) : List AccountTx → Option AccountTx
  | [] => none
  | e :: es =>
    let rest := lowestEvictable incoming es
    if canEvict incoming e then
      match rest with
      | none => some e
      | some best => if e.priority ≤ best.priority then some e else some best
    else rest

theorem lowestEvictable_mem {inc : AccountTx} {es : List AccountTx} {v : AccountTx}
    (h : lowestEvictable inc es = some v) : v ∈ es ∧ canEvict inc v = true := by
  induction es with
  | nil => simp [lowestEvictable] at h
  | cons e es ih =>
    unfold lowestEvictable at h
    split at h
    · rename_i he
      cases hr : lowestEvictable inc es with
      | none =>
        simp [hr] at h
        subst h
        exact ⟨by simp, he⟩
      | some best =>
        simp [hr] at h
        split at h
        · injection h with hv; subst hv; exact ⟨by simp, he⟩
        · injection h with hv; subst hv
          have ⟨hm, hc⟩ := ih hr
          exact ⟨by simp [hm], hc⟩
    · have ⟨hm, hc⟩ := ih h
      exact ⟨by simp [hm], hc⟩

def eraseByHash (h : Nat) : List AccountTx → List AccountTx
  | [] => []
  | e :: es => if e.hash == h then es else e :: eraseByHash h es

theorem eraseByHash_subset {h : Nat} {es : List AccountTx} {x : AccountTx}
    (hx : x ∈ eraseByHash h es) : x ∈ es := by
  induction es with
  | nil => simp [eraseByHash] at hx
  | cons e es ih =>
    unfold eraseByHash at hx
    split at hx
    · exact List.mem_cons_of_mem e hx
    · simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (ih hrest)

theorem eraseByHash_nodup_keys {h : Nat} {es : List AccountTx}
    (hn : (es.map AccountTx.key).Nodup) :
    ((eraseByHash h es).map AccountTx.key).Nodup := by
  induction es with
  | nil => simp [eraseByHash]
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold eraseByHash
    split
    · exact hn.2
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hn.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hkx⟩
      have hx' := eraseByHash_subset hx
      exact hn.1 (List.mem_map.mpr ⟨x, hx', hkx⟩)

theorem eraseByHash_sumBy_le (f : AccountTx → Nat) (h : Nat) (es : List AccountTx) :
    sumBy f (eraseByHash h es) ≤ sumBy f es := by
  induction es with
  | nil => simp [eraseByHash, sumBy]
  | cons e es ih =>
    unfold eraseByHash
    split
    · simp [sumBy]
    · simp [sumBy]; omega

theorem eraseByHash_proofCount_le (h : Nat) (es : List AccountTx) :
    ((eraseByHash h es).filter (·.isProofTx)).length ≤ (es.filter (·.isProofTx)).length := by
  induction es with
  | nil => simp [eraseByHash]
  | cons e es ih =>
    unfold eraseByHash
    split
    · cases he : e.isProofTx <;> simp [List.filter, he] <;> omega
    · cases he : e.isProofTx <;> simp [List.filter, he] <;> omega

/-- Repeatedly evict the strictly lowest-priority eligible remote entry until
    `sumSlots + need ≤ cap`, returning `(remaining, evicted)` or `none` if room
    cannot be made without violating priority/local/pending rules. -/
def evictUntil (cap need : Nat) (incoming : AccountTx) :
    Nat → List AccountTx → List AccountTx → Option (List AccountTx × List AccountTx)
  | 0, es, dropped =>
    if sumBy (·.slots) es + need ≤ cap then some (es, dropped) else none
  | fuel + 1, es, dropped =>
    if sumBy (·.slots) es + need ≤ cap then some (es, dropped)
    else match lowestEvictable incoming es with
      | none => none
      | some victim => evictUntil cap need incoming fuel (eraseByHash victim.hash es) (victim :: dropped)

theorem evictUntil_spec (cap need : Nat) (inc : AccountTx) (fuel : Nat)
    (es dropped rest out : List AccountTx)
    (hnd : (es.map AccountTx.key).Nodup)
    (hd : ∀ v ∈ dropped, canEvict inc v = true)
    (heq : evictUntil cap need inc fuel es dropped = some (rest, out)) :
    sumBy (·.slots) rest + need ≤ cap ∧
    (rest.map AccountTx.key).Nodup ∧
    (∀ x ∈ rest, x ∈ es) ∧
    (∀ v ∈ out, canEvict inc v = true) ∧
    (rest.filter (·.isProofTx)).length ≤ (es.filter (·.isProofTx)).length := by
  induction fuel generalizing es dropped with
  | zero =>
    unfold evictUntil at heq
    split at heq
    · rename_i hfit
      cases heq
      exact ⟨hfit, hnd, fun _ hx => hx, hd, Nat.le_refl _⟩
    · cases heq
  | succ f ih =>
    unfold evictUntil at heq
    split at heq
    · rename_i hfit
      cases heq
      exact ⟨hfit, hnd, fun _ hx => hx, hd, Nat.le_refl _⟩
    · cases hlow : lowestEvictable inc es with
      | none => simp [hlow] at heq
      | some victim =>
        simp only [hlow] at heq
        have ⟨_, hcan⟩ := lowestEvictable_mem hlow
        have hnd' := eraseByHash_nodup_keys (h := victim.hash) hnd
        have hd' : ∀ v ∈ victim :: dropped, canEvict inc v = true := by
          intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact hcan
          · exact hd v hv'
        have ⟨hfit, hnd2, hsub, hout, hpf⟩ := ih _ _ hnd' hd' heq
        refine ⟨hfit, hnd2, fun x hx => eraseByHash_subset (hsub x hx), hout, ?_⟩
        exact Nat.le_trans hpf (eraseByHash_proofCount_le victim.hash es)

def findByKey (k : Nat × Nat) : List AccountTx → Option AccountTx
  | [] => none
  | e :: es => if e.key == k then some e else findByKey k es

theorem findByKey_some_mem {k : Nat × Nat} {es : List AccountTx} {e : AccountTx}
    (h : findByKey k es = some e) : e ∈ es ∧ e.key = k := by
  induction es with
  | nil => simp [findByKey] at h
  | cons x xs ih =>
    unfold findByKey at h
    split at h
    · rename_i hkx
      simp only [beq_iff_eq] at hkx
      injection h with he; subst he
      exact ⟨by simp, hkx⟩
    · have ⟨hm, hk⟩ := ih h
      exact ⟨by simp [hm], hk⟩

theorem findByKey_none_not_mem {k : Nat × Nat} {es : List AccountTx}
    (h : findByKey k es = none) : k ∉ es.map AccountTx.key := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    unfold findByKey at h
    split at h
    · cases h
    · rename_i hneq
      simp only [beq_iff_eq] at hneq
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun heq => hneq heq.symm, ih h⟩

def replaceKey (tx : AccountTx) : List AccountTx → List AccountTx
  | [] => []
  | e :: es => if e.key == tx.key then tx :: es else e :: replaceKey tx es

theorem replaceKey_map_keys (tx : AccountTx) (es : List AccountTx) :
    (replaceKey tx es).map AccountTx.key = es.map AccountTx.key := by
  induction es with
  | nil => simp [replaceKey]
  | cons e es ih =>
    unfold replaceKey
    split
    · rename_i hk; simp only [beq_iff_eq] at hk; simp [hk]
    · simp [ih]

theorem replaceKey_length (tx : AccountTx) (es : List AccountTx) :
    (replaceKey tx es).length = es.length := by
  have h := congrArg List.length (replaceKey_map_keys tx es)
  simpa using h

theorem replaceKey_slots_bound (tx old : AccountTx) (es : List AccountTx)
    (hnd : (es.map AccountTx.key).Nodup)
    (hfind : findByKey tx.key es = some old) :
    sumBy (·.slots) (replaceKey tx es) + old.slots = sumBy (·.slots) es + tx.slots := by
  induction es with
  | nil => simp [findByKey] at hfind
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold findByKey at hfind
    unfold replaceKey
    split at hfind
    · rename_i hk
      simp only [hk, ↓reduceIte, sumBy]
      injection hfind with ho; subst ho
      omega
    · rename_i hnk
      simp only [hnk, Bool.false_eq_true, ↓reduceIte, sumBy]
      have hsub := ih hnd.2 hfind
      omega

def boolNat (b : Bool) : Nat := if b then 1 else 0

theorem replaceKey_proofCount (tx old : AccountTx) (es : List AccountTx)
    (hfind : findByKey tx.key es = some old) :
    ((replaceKey tx es).filter (·.isProofTx)).length + boolNat old.isProofTx =
      (es.filter (·.isProofTx)).length + boolNat tx.isProofTx := by
  induction es with
  | nil => simp [findByKey] at hfind
  | cons e es ih =>
    unfold findByKey at hfind
    unfold replaceKey
    split at hfind
    · rename_i hk
      simp only [hk, ↓reduceIte]
      injection hfind with ho; subst ho
      cases h1 : tx.isProofTx <;> cases h2 : e.isProofTx <;> simp [List.filter, boolNat, h1, h2] <;> omega
    · rename_i hnk
      simp only [hnk, Bool.false_eq_true, ↓reduceIte]
      have hsub := ih hfind
      cases he : e.isProofTx <;> simp [List.filter, he] <;> omega

structure LegacyPoolState where
  slotCap : Nat
  priceBump : Nat
  entries : List AccountTx
  usedSlots : Nat
deriving DecidableEq, Repr

def legacyPoolInit (slotCap priceBump : Nat) : LegacyPoolState :=
  ⟨slotCap, priceBump, [], 0⟩

def proofCount (es : List AccountTx) : Nat :=
  (es.filter (·.isProofTx)).length

inductive LegacyOp where
  | insertOrReplace (tx : AccountTx)
  | resetBlock (keep : AccountTx → Bool)

def legacyStep (s : LegacyPoolState) : LegacyOp → LegacyPoolState
  | .insertOrReplace tx =>
    if tx.slots == 0 || decide (tx.slots > s.slotCap) then s
    else match findByKey tx.key s.entries with
      | some old =>
        -- Same (sender, nonce) replacement requires the exact price bump,
        -- keeps total slots within slotCap, and keeps proofHeld ≤ proofTxMaxHeld.
        let okBump := priceBumpOk s.priceBump old.feeCap old.tipCap tx.feeCap tx.tipCap
        let newSlots := s.usedSlots - old.slots + tx.slots
        let newProofs := proofCount s.entries - boolNat old.isProofTx + boolNat tx.isProofTx
        if okBump && newSlots ≤ s.slotCap && newProofs ≤ proofTxMaxHeld then
          let es' := replaceKey tx s.entries
          { s with entries := es', usedSlots := sumBy (·.slots) es' }
        else s
      | none =>
        -- New (sender, nonce): enforce proof cap and evict strictly lower-priority remotes if needed.
        if s.usedSlots + tx.slots ≤ s.slotCap then
          let newProofs := proofCount s.entries + boolNat tx.isProofTx
          if newProofs ≤ proofTxMaxHeld then
            { s with entries := tx :: s.entries, usedSlots := s.usedSlots + tx.slots }
          else s
        else
          match evictUntil s.slotCap tx.slots tx s.entries.length s.entries [] with
          | none => s
          | some (rest, _) =>
            let newProofs := proofCount rest + boolNat tx.isProofTx
            if newProofs ≤ proofTxMaxHeld then
              { s with entries := tx :: rest, usedSlots := sumBy (·.slots) rest + tx.slots }
            else s
  | .resetBlock keep =>
    let es' := s.entries.filter keep
    { s with entries := es', usedSlots := sumBy (·.slots) es' }

def LegacyInv (s : LegacyPoolState) : Prop :=
  (s.entries.map AccountTx.key).Nodup ∧
  s.usedSlots = sumBy (·.slots) s.entries ∧
  s.usedSlots ≤ s.slotCap ∧
  proofCount s.entries ≤ proofTxMaxHeld ∧
  (∀ e ∈ s.entries, 1 ≤ e.slots)

theorem legacyInitInv (cap bump : Nat) : LegacyInv (legacyPoolInit cap bump) := by
  simp [LegacyInv, legacyPoolInit, sumBy, proofCount]

theorem sumBy_mem_le {α : Type} (f : α → Nat) {x : α} {xs : List α} (hx : x ∈ xs) :
    f x ≤ sumBy f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · simp [sumBy]
    · have := ih hrest; simp [sumBy]; omega

theorem proofCount_mem_ge {x : AccountTx} {xs : List AccountTx}
    (hx : x ∈ xs) (hp : x.isProofTx = true) : 1 ≤ proofCount xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · simp [proofCount, List.filter, hp]
    · have := ih hrest
      unfold proofCount
      cases hy : y.isProofTx <;> simp [List.filter, hy] <;> unfold proofCount at this <;> omega

theorem replaceKey_mem {tx : AccountTx} {es : List AccountTx} {x : AccountTx}
    (hx : x ∈ replaceKey tx es) : x = tx ∨ x ∈ es := by
  induction es with
  | nil => simp [replaceKey] at hx
  | cons e es ih =>
    unfold replaceKey at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem e hrest)
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact Or.inr (by simp)
      · rcases ih hrest with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem e hm)

theorem legacyStepInv (s : LegacyPoolState) (inv : LegacyInv s) (op : LegacyOp) :
    LegacyInv (legacyStep s op) := by
  rcases inv with ⟨hnd, hsum, hcap, hpf, hpos⟩
  cases op with
  | resetBlock keep =>
    unfold legacyStep
    dsimp only
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · exact List.Nodup.sublist (List.Sublist.map AccountTx.key (List.filter_sublist)) hnd
    · exact Nat.le_trans (sumBy_filter_le _ _ _) (hsum ▸ hcap)
    · unfold proofCount
      have hsub := List.filter_sublist (p := keep) (l := s.entries)
      have hsub2 := List.Sublist.filter (·.isProofTx) hsub
      exact Nat.le_trans (List.Sublist.length_le hsub2) hpf
    · intro e he
      exact hpos e (List.mem_filter.mp he).1
  | insertOrReplace tx =>
    unfold legacyStep
    dsimp only
    by_cases hbad : (tx.slots == 0 || decide (tx.slots > s.slotCap)) = true
    · simp only [hbad, ↓reduceIte]
      exact ⟨hnd, hsum, hcap, hpf, hpos⟩
    · have htxPos : 1 ≤ tx.slots := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
        omega
      have hbadF : (tx.slots == 0 || decide (tx.slots > s.slotCap)) = false := by
        cases hc : (tx.slots == 0 || decide (tx.slots > s.slotCap))
        · rfl
        · exact absurd hc hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
      cases hfind : findByKey tx.key s.entries with
      | some old =>
        dsimp only
        split
        · rename_i cond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
          rcases cond with ⟨⟨_, hslots⟩, hnpf⟩
          have ⟨holdMem, _⟩ := findByKey_some_mem hfind
          have holdSlotsLe : old.slots ≤ s.usedSlots := by
            rw [hsum]; exact sumBy_mem_le (·.slots) holdMem
          have hrepSum := replaceKey_slots_bound tx old s.entries hnd hfind
          have hrepPf := replaceKey_proofCount tx old s.entries hfind
          refine ⟨?_, rfl, ?_, ?_, ?_⟩
          · dsimp only; rw [replaceKey_map_keys]; exact hnd
          · dsimp only; omega
          · dsimp only
            unfold proofCount at hnpf ⊢
            cases hop : old.isProofTx
            · simp [boolNat, hop] at hnpf hrepPf; omega
            · have hge := proofCount_mem_ge holdMem hop
              unfold proofCount at hge
              simp [boolNat, hop] at hnpf hrepPf; omega
          · intro e he
            rcases replaceKey_mem he with rfl | hm
            · exact htxPos
            · exact hpos e hm
        · exact ⟨hnd, hsum, hcap, hpf, hpos⟩
      | none =>
        have hnotmem := findByKey_none_not_mem hfind
        dsimp only
        split
        · rename_i hfit
          split
          · rename_i hnpf
            refine ⟨?_, ?_, hfit, ?_, ?_⟩
            · simp [hnotmem, hnd]
            · simp [sumBy, hsum, Nat.add_comm]
            · unfold proofCount at hnpf ⊢
              cases htp : tx.isProofTx <;> simp [List.filter, boolNat, htp] at hnpf ⊢ <;> omega
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | hm
              · exact htxPos
              · exact hpos e hm
          · exact ⟨hnd, hsum, hcap, hpf, hpos⟩
        · cases hev : evictUntil s.slotCap tx.slots tx s.entries.length s.entries [] with
          | none => exact ⟨hnd, hsum, hcap, hpf, hpos⟩
          | some pair =>
            rcases pair with ⟨rest, dropped⟩
            dsimp only
            split
            · rename_i hnpf
              have ⟨hfit, hndR, hsubR, _, _⟩ :=
                evictUntil_spec s.slotCap tx.slots tx s.entries.length s.entries [] rest dropped
                  hnd (by intro _ h; simp at h) hev
              have hnotmemR : tx.key ∉ rest.map AccountTx.key := by
                intro hm
                rw [List.mem_map] at hm
                rcases hm with ⟨x, hx, hkx⟩
                exact hnotmem (List.mem_map.mpr ⟨x, hsubR x hx, hkx⟩)
              refine ⟨?_, ?_, hfit, ?_, ?_⟩
              · simp [hnotmemR, hndR]
              · simp [sumBy, Nat.add_comm]
              · unfold proofCount at hnpf ⊢
                cases htp : tx.isProofTx <;> simp [List.filter, boolNat, htp] at hnpf ⊢ <;> omega
              · intro e he
                simp only [List.mem_cons] at he
                rcases he with rfl | hm
                · exact htxPos
                · exact hpos e (hsubR e hm)
            · exact ⟨hnd, hsum, hcap, hpf, hpos⟩

theorem legacyStep_slotCap (s : LegacyPoolState) (op : LegacyOp) :
    (legacyStep s op).slotCap = s.slotCap := by
  cases op with
  | resetBlock _ => rfl
  | insertOrReplace tx =>
    unfold legacyStep
    dsimp only
    split
    · rfl
    · cases findByKey tx.key s.entries with
      | some _ => dsimp only; split <;> rfl
      | none =>
        dsimp only
        split
        · split <;> rfl
        · cases evictUntil s.slotCap tx.slots tx s.entries.length s.entries [] with
          | none => rfl
          | some _ => dsimp only; split <;> rfl

theorem legacyTraceBounded (cap bump : Nat) (ops : List LegacyOp) :
    let final := ops.foldl legacyStep (legacyPoolInit cap bump)
    LegacyInv final ∧ final.entries.length ≤ cap := by
  have hinv : LegacyInv (ops.foldl legacyStep (legacyPoolInit cap bump)) ∧
      (ops.foldl legacyStep (legacyPoolInit cap bump)).slotCap = cap := by
    suffices ∀ s, LegacyInv s →
        LegacyInv (ops.foldl legacyStep s) ∧ (ops.foldl legacyStep s).slotCap = s.slotCap from
      this _ (legacyInitInv cap bump)
    induction ops with
    | nil => intro s hs; exact ⟨hs, rfl⟩
    | cons op rest ih =>
      intro s hs
      have ⟨hi, hc⟩ := ih _ (legacyStepInv s hs op)
      exact ⟨hi, hc.trans (legacyStep_slotCap s op)⟩
  refine ⟨hinv.1, ?_⟩
  rcases hinv.1 with ⟨_, hsum, hcap, _, hpos⟩
  have hlen : ∀ es : List AccountTx, (∀ e ∈ es, 1 ≤ e.slots) → es.length ≤ sumBy (·.slots) es := by
    intro es hp
    induction es with
    | nil => simp [sumBy]
    | cons e es ih =>
      have h1 := hp e (by simp)
      have h2 := ih (fun x hx => hp x (by simp [hx]))
      simp [sumBy]; omega
  rw [hinv.2] at hcap
  exact Nat.le_trans (hlen _ hpos) (hsum ▸ hcap)

/-- Every victim chosen by `evictUntil` is strictly lower-priority, non-local,
    and (when the incoming tx is gapped/queued) non-pending. -/
theorem evictionOnlyDropsLowerPriority (cap need : Nat) (inc : AccountTx) (fuel : Nat)
    (es rest dropped : List AccountTx)
    (hnd : (es.map AccountTx.key).Nodup)
    (hev : evictUntil cap need inc fuel es [] = some (rest, dropped)) :
    ∀ v ∈ dropped, v.isLocal = false ∧ v.priority < inc.priority ∧
      (inc.isPending = false → v.isPending = false) := by
  have ⟨_, _, _, hout, _⟩ :=
    evictUntil_spec cap need inc fuel es [] rest dropped hnd (by intro _ h; simp at h) hev
  intro v hv
  have hcan := hout v hv
  simp only [canEvict, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at hcan
  refine ⟨hcan.1.1, hcan.1.2, ?_⟩
  intro hgap
  rcases hcan.2 with hp | hnp
  · simp [hgap] at hp
  · exact hnp

end Ghost.TxPool

#print axioms Ghost.TxPool.bundleGasMonotone
#print axioms Ghost.TxPool.bundleGasCapacitySound
#print axioms Ghost.TxPool.maxBlockBundleCapacity
#print axioms Ghost.TxPool.ghostPoolInitInv
#print axioms Ghost.TxPool.ghostPoolStepInv
#print axioms Ghost.TxPool.ghostPoolTraceInv
#print axioms Ghost.TxPool.ghostPoolMemoryBound
#print axioms Ghost.TxPool.priceBumpStrictIncrease
#print axioms Ghost.TxPool.priceBumpRejectsEqual
#print axioms Ghost.TxPool.priceBumpRejectsUnderpriced
#print axioms Ghost.TxPool.priceBumpMonotone
#print axioms Ghost.TxPool.legacyInitInv
#print axioms Ghost.TxPool.legacyStepInv
#print axioms Ghost.TxPool.legacyTraceBounded
#print axioms Ghost.TxPool.evictionOnlyDropsLowerPriority
