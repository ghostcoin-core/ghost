import CoinRefresh

namespace Ghost.CoinRecovery
open Ghost.Recovery

-- Specification of a retained prefix. Every one of its blocks is already
-- deep enough to track all positive fresh matches. Only a full tree
-- freezes its paths here, leaving the current frontier ready to grow.
def saveOne (s : Saved) (b : Packet) : Saved :=
  ⟨b.atBlock,applyPacket b.atBlock.height s.snapshot b,some b.anchor⟩

def store (s : Saved) (bs : List Packet) := bs.foldl saveOne s

theorem storedProjection (s : Saved) (bs : List Packet) :
    (store s bs).snapshot.progress = through s.snapshot.progress bs ∧
    (store s bs).snapshot.data.book =
      collect s.snapshot.data.book (bs.flatMap Packet.decisions) := by
  induction bs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    change (store (saveOne s b) bs).snapshot.progress = _ ∧
      (store (saveOne s b) bs).snapshot.data.book = _
    rw [(ih _).1,(ih _).2]
    have book : (saveOne s b).snapshot.data.book = collect s.snapshot.data.book b.decisions := by
      simp [saveOne,applyPacket,Packet.decisions]
      split <;> simp [Local.freeze,rowsBook]
    simp only [book,List.flatMap_cons,collect,List.foldl_append]
    exact ⟨rfl,trivial⟩

private theorem packetRec {P : List Packet → Prop} (bs : List Packet) (empty : P [])
    (add : ∀ xs b, P xs → P (xs ++ [b])) : P bs := by
  suffices h : ∀ ys : List Packet, P ys.reverse by simpa using h bs.reverse
  intro ys
  induction ys with
  | nil => exact empty
  | cons b ys ih => rw [List.reverse_cons]; exact add _ b ih

theorem throughSaved (cut : Nat) (s : Saved) (bs : List Packet) (target : Boundary)
    (path : Linked s.last (bs.map Packet.block) target) (settled : target.height ≤ cut) :
    (store s bs).last = target ∧
    (execute cut s bs).live = (activate cut (store s bs)).live ∧
    (execute cut s bs).staged = (if target.height = cut then store s bs else s) := by
  induction bs using packetRec generalizing target with
  | empty =>
    cases path
    simp [execute,continueScan,activate,store]
  | add xs b ih =>
    rw [List.map_append,List.map_singleton] at path
    obtain ⟨mid,before,edge,rfl⟩ := snoc path
    have up : b.atBlock.height = mid.height + 1 := edge.1
    change b.atBlock.height ≤ cut at settled
    have low : mid.height < cut := by omega
    obtain ⟨last,live,_⟩ := ih mid before (by omega)
    have direct : (execute cut s xs).live = (store s xs).snapshot := by
      rw [live]
      simp [activate,last,Nat.ne_of_gt low]
    have endStep : execute cut s (xs ++ [b]) = stage cut (execute cut s xs) b := by
      simp [execute,continueScan]
    have endStore : store s (xs ++ [b]) = saveOne (store s xs) b := by simp [store]
    have prior := (ih mid before (by omega)).2.2
    rw [if_neg (Nat.ne_of_lt low)] at prior
    rw [endStep,endStore]
    by_cases eq : b.atBlock.height = cut
    · simp [stage,activate,saveOne,direct,Packet.block,eq]
    · simp [stage,activate,saveOne,direct,Packet.block,prior,eq,Ne.symm eq,
        applyStable settled (Nat.le_refl _)]

theorem laterOnly (cut : Nat) (t : Trial) (bs : List Packet)
    (later : ∀ p ∈ bs, cut < p.atBlock.height) :
    (continueScan cut t bs).staged = t.staged := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    change (continueScan cut (stage cut t b) bs).staged = _
    rw [ih _ (fun p h => later p (List.mem_cons_of_mem _ h))]
    simp [stage,Nat.ne_of_gt (later b (by simp))]

theorem captured (s : Saved) (before after : List Packet) (mid tip : Boundary)
    (left : Linked s.last (before.map Packet.block) mid)
    (right : Linked mid (after.map Packet.block) tip) :
    (execute mid.height s (before ++ after)).staged = store s before := by
  have later (p : Packet) (mem : p ∈ after) : mid.height < p.atBlock.height := by
    have inBlocks : p.block ∈ after.map Packet.block := List.mem_map_of_mem mem
    obtain ⟨i,hi,atIndex⟩ := List.mem_iff_getElem.mp inBlocks
    have same := reaches right i hi
    rw [atIndex] at same
    change p.atBlock.height = _ at same
    omega
  have joined : execute mid.height s (before ++ after) =
      continueScan mid.height (execute mid.height s before) after := by
    simp [execute,continueScan]
  rw [joined,laterOnly _ _ _ later,(throughSaved _ _ _ _ left (Nat.le_refl _)).2.2,if_pos rfl]

theorem refreshSaved {s : Session} {c : Chain} {bs : List Packet}
    (bounded : c.tip.height ≤ maxHeight) (ok : (refresh s c bs).2.success = true) :
    let prior := bs.take (c.cut - s.saved.last.height)
    (refresh s c bs).1.saved = store s.saved prior ∧
      (refresh s c bs).1.saved.last.height = c.cut ∧
      (refresh s c bs).1.saved.snapshot.progress.log =
        s.saved.snapshot.progress.log ++ logs (prior.map Packet.block) := by
  let n := c.cut - s.saved.last.height
  have facts := (acceptedIff _ _ _ bounded).mp ok
  have linked := facts.2.2.2.2.1
  have le : s.saved.last.height ≤ c.cut := facts.2.1
  have count := successfulRange bounded ok
  have limit : c.cut ≤ c.tip.height := Nat.sub_le _ _
  have fit : n ≤ bs.length := by unfold n; omega
  have parts : Linked s.saved.last
      ((bs.take n).map Packet.block ++ (bs.drop n).map Packet.block) c.tip := by
    rw [← List.map_append,List.take_append_drop]
    exact linked
  obtain ⟨mid,prior,suffix⟩ := Ghost.Recovery.splitAt parts
  have atCut : mid.height = c.cut := by
    rw [covers prior,List.length_map,List.length_take,Nat.min_eq_left fit]
    unfold n
    omega
  have saved : (refresh s c bs).1.saved = store s.saved (bs.take n) := by
    rw [commitOnly ok]
    change (execute c.cut s.saved bs).staged = _
    have cap := captured _ _ _ _ _ prior suffix
    rw [List.take_append_drop,atCut] at cap
    exact cap
  rw [saved]
  exact ⟨rfl,(congrArg Boundary.height (throughSaved _ _ _ _ prior (Nat.le_refl _)).1).trans atCut,
    by rw [(storedProjection ..).1,allSpends]⟩

theorem newCapture (cut : Nat) (t u : Trial) (bs : List Packet) (same : t.live = u.live)
    (hit : ∃ p ∈ bs, p.atBlock.height = cut) :
    continueScan cut t bs = continueScan cut u bs := by
  induction bs generalizing t u with
  | nil => simp at hit
  | cons b bs ih =>
    change continueScan cut (stage cut t b) bs = continueScan cut (stage cut u b) bs
    by_cases eq : b.atBlock.height = cut
    · rw [show stage cut t b = stage cut u b by simp [stage,same,eq]]
    · apply ih _ _ (by simp [stage,same,eq])
      simpa [eq] using hit

theorem replay (cut : Nat) (s : Saved) (before after : List Packet) (mid tip : Boundary)
    (left : Linked s.last (before.map Packet.block) mid)
    (right : Linked mid (after.map Packet.block) tip)
    (lo : mid.height ≤ cut) (hi : cut ≤ tip.height) :
    execute cut s (before ++ after) = execute cut (store s before) after := by
  obtain ⟨_,live,kept⟩ := throughSaved cut s before mid left lo
  rw [show execute cut s (before ++ after) = continueScan cut (execute cut s before) after by
    simp [execute,continueScan]]
  rcases Nat.eq_or_lt_of_le lo with same | advance
  · rw [if_pos same] at kept
    have t : execute cut s before = activate cut (store s before) := by
      rw [← show (activate cut (store s before)).staged = store s before from rfl] at kept
      exact Trial.mk.injEq _ _ _ _ |>.mpr ⟨live,kept⟩
    rw [t]
    rfl
  · obtain ⟨i,hi,hit⟩ := (contiguous right cut).mp ⟨advance,hi⟩
    rw [List.getElem_map] at hit
    exact newCapture _ _ _ _ live ⟨_,List.getElem_mem _,hit⟩

theorem equalToReplay {s : Session} {c : Chain} {before after : List Packet}
    (left : Linked s.saved.last (before.map Packet.block) (store s.saved before).last)
    (bounded : c.tip.height ≤ maxHeight)
    (full : (refresh s c (before ++ after)).2.success = true)
    (incremental : (refresh {s with saved := store s.saved before} c after).2.success = true) :
    refresh s c (before ++ after) = refresh {s with saved := store s.saved before} c after := by
  have accepted := (acceptedIff _ _ _ bounded).mp incremental
  have same := replay c.cut _ _ _ _ _ left accepted.2.2.2.2.1 accepted.2.1 (Nat.sub_le _ _)
  rw [commitOnly full,commitOnly incremental]
  simp only [trial,same]

theorem evidenceAppend (s : Progress) (before after : List Packet) :
    evidence s (before ++ after) ↔ evidence s before ∧ evidence (through s before) after := by
  induction before generalizing s with
  | nil => simp [evidence,through]
  | cons b bs ih => simp [evidence,ih,through,and_assoc]

theorem storedBoundary (c : Chain) (s : Saved) (bs : List Packet)
    (base : consistent c.selection s.last)
    (known : ∀ p ∈ bs, consistent c.selection p.atBlock) :
    consistent c.selection (store s bs).last := by
  induction bs generalizing s with
  | nil => exact base
  | cons b bs ih =>
    exact ih (saveOne s b) (known b (by simp)) (fun p h => known p (List.mem_cons_of_mem b h))

-- Given a successful replay, every settled prefix of those same packets
-- is reusable. The conclusion is equality of the returned history and the
-- entire next session. It includes arbitrary replacement of the suffix.
theorem fromFullReplay {s : Session} {c : Chain} {before after : List Packet}
    (bounded : c.tip.height ≤ maxHeight)
    (full : (refresh s c (before ++ after)).2.success = true)
    (depth : s.saved.last.height + before.length ≤ c.cut) :
    refresh {s with saved := store s.saved before} c after = refresh s c (before ++ after) := by
  obtain ⟨network,_,genesis,base,linked,known,verified,clean⟩ :=
    (acceptedIff _ _ _ bounded).mp full
  rw [List.map_append] at linked
  obtain ⟨mid,left,right⟩ := Ghost.Recovery.splitAt linked
  have eq := (throughSaved _ _ _ _ left (Nat.le_refl _)).1
  subst mid
  apply Eq.symm
  apply equalToReplay left bounded full
  apply (acceptedIff _ _ _ bounded).mpr
  have atHeight := covers left
  rw [List.length_map] at atHeight
  have settled : (store s.saved before).last.height ≤ c.cut := by rw [atHeight]; exact depth
  have consistentBefore := storedBoundary c s.saved before base
    (fun p h => known p (List.mem_append_left _ h))
  refine ⟨network,settled,genesis,consistentBefore,right,?_,?_,?_⟩
  · exact fun p h => known p (List.mem_append_right _ h)
  · simp only [(storedProjection ..).1]
    exact ((evidenceAppend ..).mp verified).2
  · simp only [(storedProjection ..).2]
    rw [List.flatMap_append,collect,List.foldl_append] at clean
    exact clean

-- In the other direction, a refresh checks only the saved boundary and
-- the new suffix. Replaying its older packets also requires that the
-- selected hashes (where available) still agree there.
theorem fromRefresh {s : Session} {c : Chain} {before after : List Packet}
    (bounded : c.tip.height ≤ maxHeight)
    (left : Linked s.saved.last (before.map Packet.block) (store s.saved before).last)
    (checked : evidence s.saved.snapshot.progress before)
    (base : consistent c.selection s.saved.last)
    (known : ∀ b ∈ before, consistent c.selection b.atBlock)
    (ok : (refresh {s with saved := store s.saved before} c after).2.success = true) :
    refresh {s with saved := store s.saved before} c after = refresh s c (before ++ after) := by
  obtain ⟨network,depth,genesis,_,right,suffix,passed,clean⟩ := (acceptedIff _ _ _ bounded).mp ok
  have height := covers left
  change (store s.saved before).last.height ≤ c.tip.height - 2 at depth
  apply Eq.symm
  apply equalToReplay left bounded _ ok
  apply (acceptedIff _ _ _ bounded).mpr
  refine ⟨network,by omega,genesis,base,?_,?_,?_,?_⟩
  · rw [List.map_append]
    exact splice left right
  · intro b mem
    exact (List.mem_append.mp mem).elim (known b) (suffix b)
  · apply (evidenceAppend ..).mpr
    simp only [checked,true_and]
    simp only [(storedProjection ..).1] at passed
    exact passed
  · simp only [(storedProjection ..).2] at clean
    rw [List.flatMap_append,collect,List.foldl_append]
    exact clean

def reusable (s : Session) (c : Chain) (bs : List Packet) :=
  bs.take (c.cut - s.saved.last.height)

theorem checkedPrefix {s : Session} {c : Chain} {bs : List Packet}
    (bounded : c.tip.height ≤ maxHeight) (ok : (refresh s c bs).2.success = true) :
    let kept := reusable s c bs
    (refresh s c bs).1 = {s with saved := store s.saved kept} ∧
    Linked s.saved.last (kept.map Packet.block) (store s.saved kept).last ∧
    evidence s.saved.snapshot.progress kept := by
  let n := c.cut - s.saved.last.height
  obtain ⟨_,_,_,_,linked,_,verified,_⟩ := (acceptedIff _ _ _ bounded).mp ok
  have split : bs.take n ++ bs.drop n = bs := List.take_append_drop ..
  rw [← split,List.map_append] at linked
  rw [← split,evidenceAppend] at verified
  obtain ⟨mid,left,_⟩ := Ghost.Recovery.splitAt linked
  have same := (throughSaved _ _ _ _ left (Nat.le_refl _)).1
  rw [← same] at left
  refine ⟨?_,left,verified.1⟩
  have saved := (refreshSaved bounded ok).1
  rw [commitOnly ok] at saved ⊢
  exact congrArg (fun state => {s with saved := state}) saved

theorem twoScans {s : Session} {old current : Chain} {bs tail : List Packet}
    (oldHeight : old.tip.height ≤ maxHeight) (newHeight : current.tip.height ≤ maxHeight)
    (first : (refresh s old bs).2.success = true)
    (second : (refresh (refresh s old bs).1 current tail).2.success = true)
    (base : consistent current.selection s.saved.last)
    (known : ∀ b ∈ reusable s old bs, consistent current.selection b.atBlock) :
    refresh (refresh s old bs).1 current tail = refresh s current (reusable s old bs ++ tail) := by
  obtain ⟨same,left,checked⟩ := checkedPrefix oldHeight first
  rw [same] at second ⊢
  exact fromRefresh newHeight left checked base known second

theorem selectedMarkers {s : Session} {c : Chain} {bs : List Packet}
    {low : LowIndex} {base frozen final : Leaves} {remaining : Ledger}
    (bounded : c.tip.height ≤ maxHeight) (ok : (refresh s c bs).2.success = true)
    (prior : entries base = s.saved.snapshot.progress.log)
    (sentinel : base.length = s.saved.snapshot.progress.log.length + 1)
    (saved : Appends low base (logs ((reusable s c bs).map Packet.block)) frozen)
    (tail : Appends low frozen remaining final) :
    let keep := (refresh s c bs).1.saved.snapshot.progress.log
    rewindTo low final (keep.length + 1) = frozen ∧ entries frozen = keep := by
  have ledger := (ledgerExact saved).1
  rw [prior] at ledger
  have retained : entries frozen = (refresh s c bs).1.saved.snapshot.progress.log :=
    ledger.trans (refreshSaved bounded ok).2.2.symm
  have count := (ledgerExact saved).2
  have length : (refresh s c bs).1.saved.snapshot.progress.log.length + 1 = frozen.length := by
    rw [← retained,ledger,List.length_append]
    omega
  exact ⟨by rw [length,undoTrial tail],retained⟩

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.storedProjection
#print axioms Ghost.CoinRecovery.throughSaved
#print axioms Ghost.CoinRecovery.laterOnly
#print axioms Ghost.CoinRecovery.captured
#print axioms Ghost.CoinRecovery.refreshSaved
#print axioms Ghost.CoinRecovery.newCapture
#print axioms Ghost.CoinRecovery.replay
#print axioms Ghost.CoinRecovery.equalToReplay

#print axioms Ghost.CoinRecovery.evidenceAppend
#print axioms Ghost.CoinRecovery.storedBoundary
#print axioms Ghost.CoinRecovery.fromFullReplay
#print axioms Ghost.CoinRecovery.fromRefresh
#print axioms Ghost.CoinRecovery.checkedPrefix
#print axioms Ghost.CoinRecovery.twoScans
#print axioms Ghost.CoinRecovery.selectedMarkers
