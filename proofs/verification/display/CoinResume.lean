import CoinStream

namespace Ghost.Display

-- Only decoded receipt rows enter the position counter. Keep the block
-- boundaries, including blocks that append nothing.
def coinRows (e : CoinEvidence) (hs : List CoinHeader) :=
  hs.map (fun h => e.entries h.receipts)

private theorem continueReceipts {e : CoinEvidence} {first boundary : CoinHeader}
    {prior saved : List CoinEvent} {before : List CoinHeader}
    (checked : extendCoins e first prior before = some (boundary, saved))
    (after : List CoinHeader) :
    extendCoins e first prior (before ++ after) = extendCoins e boundary saved after := by
  induction before generalizing first prior with
  | nil =>
    simp [extendCoins] at checked
    obtain ⟨rfl, rfl⟩ := checked
    rfl
  | cons h hs ih =>
    simp only [List.cons_append, extendCoins] at checked ⊢
    split at checked
    · rename_i ok
      rw [if_pos ok]
      exact ih checked
    · contradiction

private theorem continuePositions {first edge : CoinCursor} {before : List (List CoinEvent)}
    (checked : readBlocks first before = some edge) (after : List (List CoinEvent)) :
    readBlocks first (before ++ after) = readBlocks edge after := by
  induction before generalizing first with
  | nil =>
    simp [readBlocks] at checked
    subst first
    rfl
  | cons h hs ih =>
    simp only [List.cons_append, readBlocks] at checked ⊢
    split at checked
    · contradiction
    · exact ih checked

def replayCoins (e : CoinEvidence) (anchor : CoinHeader) (hs : List CoinHeader) := do
  let (tip, out) ← restoreCoins e anchor hs
  let cursor ← readBlocks ⟨0,0⟩ (coinRows e (anchor :: hs))
  return (tip, out, cursor)

-- The saved state ends at the old settled block, inclusive. The two
-- blocks after it must be replayed, even on an unchanged tip.
def resumeCoins (e : CoinEvidence) (best : Nat → Option CoinHeader)
    (boundary previous : CoinHeader) (saved : List CoinEvent) (edge : CoinCursor)
    (suffix : List CoinHeader) : Option (CoinHeader × List CoinEvent × CoinCursor) :=
  if best boundary.height = some boundary ∧ best previous.height = some previous ∧
      boundary.height + 2 = previous.height ∧ suffix[1]? = some previous then do
    let (tip, out) ← extendCoins e boundary saved suffix
    let cursor ← readBlocks edge (coinRows e suffix)
    return (tip, out, cursor)
  else none

/-- On an extension containing both exact checked headers, reusing the
    verified prefix gives the same refusal or the same complete ordered
    events, final header and position as a replay from the empty anchor.
    Neither a correct suffix nor a successful final replay is assumed. -/
theorem checkedCoinResume {e : CoinEvidence} {best : Nat → Option CoinHeader}
    {anchor boundary previous : CoinHeader} {before : List CoinHeader}
    {saved : List CoinEvent} {edge : CoinCursor}
    (receipts : restoreCoins e anchor before = some (boundary, saved))
    (positions : readBlocks ⟨0,0⟩ (coinRows e (anchor :: before)) = some edge)
    (settled : best boundary.height = some boundary)
    (oldTip : best previous.height = some previous)
    (depth : boundary.height + 2 = previous.height)
    (near : CoinHeader) (extra : List CoinHeader) :
    resumeCoins e best boundary previous saved edge (near :: previous :: extra) =
      replayCoins e anchor (before ++ near :: previous :: extra) := by
  let suffix := near :: previous :: extra
  have rows : coinRows e (anchor :: (before ++ suffix)) =
      coinRows e (anchor :: before) ++ coinRows e suffix := by
    simp [coinRows]
  have receipts' : restoreCoins e anchor (before ++ suffix) =
      extendCoins e boundary saved suffix := by
    unfold restoreCoins at receipts ⊢
    split at receipts
    · rename_i ok
      rw [if_pos ok]
      exact continueReceipts receipts suffix
    · contradiction
  change resumeCoins e best boundary previous saved edge suffix = replayCoins e anchor (before ++ suffix)
  unfold replayCoins resumeCoins
  rw [if_pos ⟨settled, oldTip, depth, rfl⟩, receipts', rows, continuePositions positions]

private theorem emitted {e : CoinEvidence} {first tip : CoinHeader}
    {prior out : List CoinEvent} {hs : List CoinHeader}
    (checked : extendCoins e first prior hs = some (tip, out)) :
    out = prior ++ (coinRows e hs).flatten := by
  induction hs generalizing first prior with
  | nil =>
    simp [extendCoins] at checked
    simp [coinRows, checked.2]
  | cons h hs ih =>
    simp only [extendCoins] at checked
    split at checked
    · simpa [coinRows, List.append_assoc] using ih checked
    · contradiction

/-- At a checked selected tip, an accepted continuation gives every
    authenticated event at its exact global position. Every intermediate
    spent root, including both blocks checked again, agrees with history. -/
theorem resumedCoinHistory {e : CoinEvidence} {best : Nat → Option CoinHeader}
    {history : CoinHeader → List CoinEvent} {onChain : CoinHeader → Prop}
    (valid : ValidCoins e onChain history)
    {anchor boundary previous tip : CoinHeader} {before suffix : List CoinHeader}
    {saved out : List CoinEvent} {edge cursor : CoinCursor}
    (receipts : restoreCoins e anchor before = some (boundary, saved))
    (positions : readBlocks ⟨0,0⟩ (coinRows e (anchor :: before)) = some edge)
    (trusted : onChain tip)
    (ok : resumeCoins e best boundary previous saved edge suffix = some (tip, out, cursor)) :
    out = history tip ∧ nextLeaf cursor = out.length ∧
    out.map leafIndex = List.range' 0 out.length ∧
    ∀ h ∈ anchor :: (before ++ suffix), onChain h ∧ e.markerRoot (history h) = h.roots.2.2 := by
  have complete : replayCoins e anchor (before ++ suffix) = some (tip, out, cursor) := by
    have guard := ok
    unfold resumeCoins at guard
    split at guard
    · rename_i conditions
      obtain ⟨settled, oldTip, depth, second⟩ := conditions
      match suffix with
      | [] | [_] => contradiction
      | near :: prev :: extra =>
        have same : prev = previous := Option.some.inj second
        subst prev
        rw [← checkedCoinResume receipts positions settled oldTip depth]
        exact ok
    · contradiction
  unfold replayCoins at complete
  obtain ⟨⟨last, events⟩, restored, rest⟩ := Option.bind_eq_some_iff.mp complete
  obtain ⟨endAt, read, done⟩ := Option.bind_eq_some_iff.mp rest
  change some (last, events, endAt) = some (tip, out, cursor) at done
  simp only [Option.some.injEq, Prod.mk.injEq] at done
  obtain ⟨rfl, rfl, rfl⟩ := done
  obtain ⟨allEvents, checked⟩ := receiptHistory valid trusted restored
  obtain ⟨_, _, count, order⟩ := streamPositions (by decide) read
  have rows : events = (coinRows e (anchor :: (before ++ suffix))).flatten := by
    unfold restoreCoins at restored
    split at restored
    · exact emitted restored
    · contradiction
  rw [← rows] at count order
  exact ⟨allEvents, by simpa [nextLeaf] using count, order, checked⟩

-- A match includes the complete authenticated event. Spent status is
-- evaluated against all markers at the new tip, even for an older match.
def holderRows (opens : CoinEvent → Bool) (marker : CoinEvent → Nat) (xs : List CoinEvent) :=
  (xs.filter opens).map (fun x => (x, xs.any (fun y => y.marker == some (marker x))))

/-- Previously opened rows and their spent bits are unchanged when new
    events neither open for this holder nor spend any previous match.
    Eligibility and the path at the new settled root are separate checks. -/
theorem holderRowsStable {opens : CoinEvent → Bool} {marker : CoinEvent → Nat}
    {old extra : List CoinEvent}
    (noMatch : extra.any opens = false)
    (noSpend : ∀ x ∈ old, opens x = true →
      extra.any (fun y => y.marker == some (marker x)) = false) :
    holderRows opens marker (old ++ extra) = holderRows opens marker old := by
  have empty : extra.filter opens = [] :=
    List.filter_eq_nil_iff.mpr (List.any_eq_false.mp noMatch)
  unfold holderRows
  rw [List.filter_append, empty, List.append_nil]
  apply List.map_inj_left.mpr
  intro x mem
  obtain ⟨present, opened⟩ := List.mem_filter.mp mem
  simp only [List.any_append, noSpend x present opened, Bool.or_false]

-- The amount projection returns the values of public commits only,
-- in receipt order. A reveal's remainder is not a new public commit.
def amountCount (values : Nat → List Nat) (amount : Nat) (hs : List CoinHeader) :=
  (hs.flatMap (fun h => values h.receipts)).count amount

/-- Cache only the total through the settled header. From the two
    previously unsettled blocks and n appended blocks, exactly n enter
    the new settled prefix. Both its total and the tip total agree with
    a full scan, even when n is zero or one. -/
theorem amountCountOnce (values : Nat → List Nat) (amount : Nat)
    (before : List CoinHeader) (near previous : CoinHeader) (extra : List CoinHeader)
    {saved : Nat} (exactCount : saved = amountCount values amount before) :
    let suffix := near :: previous :: extra
    let whole := before ++ suffix
    let settled := saved + amountCount values amount (suffix.take extra.length)
    settled = amountCount values amount (whole.take (whole.length - 2)) ∧
    settled + amountCount values amount (suffix.drop extra.length) =
      amountCount values amount whole ∧
    (suffix.drop extra.length).length = 2 := by
  intro suffix whole settled
  have total (xs ys : List CoinHeader) : amountCount values amount (xs ++ ys) =
      amountCount values amount xs + amountCount values amount ys := by
    simp [amountCount]
  have length : suffix.length = extra.length + 2 := by simp [suffix]
  have boundary : whole.length - 2 = before.length + extra.length := by
    rw [show whole = before ++ suffix from rfl, List.length_append, length]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [boundary, show whole = before ++ suffix from rfl, List.take_append]
    rw [List.take_of_length_le (Nat.le_add_right before.length extra.length)]
    simp [settled, total, exactCount]
  · unfold settled whole
    rw [Nat.add_assoc, ← total, List.take_append_drop, total, exactCount]
  · rw [List.length_drop, length]
    omega

end Ghost.Display

#print axioms Ghost.Display.checkedCoinResume
#print axioms Ghost.Display.resumedCoinHistory
#print axioms Ghost.Display.holderRowsStable
#print axioms Ghost.Display.amountCountOnce
