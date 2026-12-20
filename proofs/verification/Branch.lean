import RootIndex
import Content

/- Replacing a branch in the node's selected view. The model is
   conditional on a correct common prefix, atomic visibility of the batch
   and the ability to restore a block's prior state. No choice of winning
   branch or execution of the storage engine is assumed to be proved. -/
namespace Ghost.Opening

structure Query where
  kind : Kind
  root : Digest

structure Block where
  coinRoot : Option Digest
  dataRoot : Option Digest
  entries : List Entry

def Use.query (u : Use) : Query := ⟨u.kind,u.packet.digest nodeRoot⟩

def Block.header (b : Block) : Kind → Option Digest
  | .coinV2 => b.coinRoot
  | .dataV2 => b.dataRoot

def Query.hit (q : Query) (b : Block) : Bool :=
  match b.header q.kind with
  | none => false
  | some r => decide (∀ i, r i = q.root i)

def Query.path (q : Query) (bs : List Block) := bs.map q.hit

theorem inHistory (q : Query) (bs : List Block) :
    Root.hits (q.path bs) = true ↔ ∃ b ∈ bs, b.header q.kind = some q.root := by
  rw [Root.hits,Root.firstHit,Query.path,List.mem_map]
  have ok (b : Block) : q.hit b = true ↔ b.header q.kind = some q.root := by
    unfold Query.hit
    cases b.header q.kind with
    | none => simp
    | some r => simp [funext_iff]
  simp only [ok]

abbrev Positions := Query → Option Nat
def rebuild (bs : List Block) : Positions := fun q => Root.first 0 (q.path bs)

structure View where
  blocks : List Block
  index : Option Positions

def View.aligned (v : View) : Prop := ∀ ix, v.index = some ix → ix = rebuild v.blocks

-- For a ready index, the common prefix, its canonical extension and the
-- candidate's side suffix are the three paths seen by the lookup loop.
def View.permits (v : View) (stem side : List Block) (q : Query) : Bool :=
  let walk := Root.walk (q.path (stem++side)).reverse
  match v.index with
  | none => walk
  | some ix =>
    Root.nodeDecision walk (Root.lookup (Root.hits (q.path side)) (ix q)
      (stem.length-1) true true true true)

theorem selectedRoot {v : View} {stem indexed side : List Block}
    (index : v.aligned) (source : v.blocks = stem++indexed) (base : 0 < stem.length)
    (q : Query) : v.permits stem side q = true ↔
      ∃ b ∈ stem++side, b.header q.kind = some q.root := by
  rw [← inHistory]
  unfold View.permits
  cases ready : v.index with
  | none => simp [Root.walkOK]
  | some ix =>
    rw [index ix ready, source]
    have size : (q.path stem).length = stem.length := List.length_map q.hit
    have h := Root.stillChecksOnSide (q.path stem) (q.path indexed) (q.path side)
      (by omega) true
    rw [size] at h
    simp only [rebuild,Query.path,List.map_append,Root.walkOK] at h ⊢
    rw [h]

-- Only the current history enters replay. A replacement uses the
-- common prefix and the incoming suffix, with no events from the old tip.
def events (bs : List Block) := bs.flatMap Block.entries
def View.result (v : View) (s : Spend.Store) := replay s (events v.blocks)

theorem replayAppend (s : Spend.Store) (a b : List Entry) :
    replay s (a++b) =
      let prior := replay s a
      let rest := replay prior.1 b
      (rest.1,prior.2++rest.2) := by
  induction a generalizing s with
  | nil => simp [replay]
  | cons e es ih => simp [replay,ih,List.append_assoc]

theorem branchState {v : View} {stem fresh : List Block}
    (source : v.blocks = stem ++ fresh) (s : Spend.Store) :
    v.result s =
      let prefixState := replay s (events stem)
      let newTip := replay prefixState.1 (events fresh)
      (newTip.1,prefixState.2++newTip.2) := by
  simp only [View.result,source,events,List.flatMap_append,replayAppend]

inductive Update where
  | incremental
  | rebuildAll
  | invalidate
  | abort

def applyPlan (old : Option Positions) (stem discard fresh : List Block) : Positions :=
  fun q =>
    let current := (old.getD (fun _ => none)) q
    (Root.move (q.path stem) (q.path discard) (q.path fresh) current).getD
      (rebuild (stem++fresh) q)

def View.replace (v : View) (stem discard fresh : List Block) : Update → View
  | .abort => v
  | .invalidate => ⟨stem++fresh,none⟩
  | .rebuildAll => ⟨stem++fresh,some (rebuild (stem++fresh))⟩
  | .incremental => ⟨stem++fresh,some (applyPlan v.index stem discard fresh)⟩

def Legal (v : View) (stem discard : List Block) (mode : Update) :=
  v.blocks = stem ++ discard ∧ 0 < stem.length ∧
  (mode = .incremental → ∃ ix, v.index = some ix)

theorem alignedAfter {v : View} {stem discard mode}
    (prior : v.aligned) (legal : Legal v stem discard mode) (fresh : List Block) :
    (v.replace stem discard fresh mode).aligned := by
  cases mode with
  | abort => exact prior
  | invalidate => intro ix h; contradiction
  | rebuildAll => exact fun _ h => (Option.some.inj h).symm
  | incremental =>
    obtain ⟨pos,ready⟩ := legal.2.2 rfl
    have same := prior pos ready
    rw [legal.1] at same
    intro ix h
    have upd : applyPlan v.index stem discard fresh = ix := Option.some.inj h
    rw [← upd,ready,same]
    funext q
    have result := (Root.moveIsRebuild (q.path stem) (q.path discard) (q.path fresh)).2
    simp only [applyPlan,Option.getD_some,View.replace,rebuild,Query.path,List.map_append] at result ⊢
    rw [result]
    rfl

-- All accepted attempts pass the ordinary statement checks and refer
-- to a root carried by a strictly earlier block in this history.
def Supported (K : Hash) (before : List Block) : List Block → Prop
  | [] => True
  | b :: bs =>
    (∀ u, Entry.attempt u ∈ b.entries →
      Verified K u ∧ ∃ p ∈ before, p.header u.kind = some (u.packet.digest nodeRoot)) ∧
    Supported K (before ++ [b]) bs

def Incoming (v : View) (K : Hash) (stem side : List Block) : List Block → Prop
  | [] => True
  | b :: bs =>
    (∀ u, Entry.attempt u ∈ b.entries → Verified K u ∧ v.permits stem side u.query = true) ∧
    Incoming v K stem (side ++ [b]) bs

theorem supportedAppend (K : Hash) (before stem rest : List Block) :
    Supported K before (stem++rest) ↔
      Supported K before stem ∧ Supported K (before++stem) rest := by
  induction stem generalizing before with
  | nil => simp [Supported]
  | cons b bs ih =>
    simp only [List.cons_append, Supported, ih,List.append_assoc,List.nil_append,and_assoc]

theorem incomingRoots {v K stem discard side fresh}
    (aligned : View.aligned v) (source : v.blocks = stem++discard) (base : 0 < stem.length)
    (read : Incoming v K stem side fresh) :
    Supported K (stem++side) fresh := by
  induction fresh generalizing side with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := read
    refine ⟨?_,?_⟩
    · intro u h
      exact ⟨(head u h).1, (selectedRoot aligned source base u.query).mp (head u h).2⟩
    · rw [List.append_assoc]
      exact ih tail

theorem supportedSound {before bs K} (h : Supported K before bs) :
    Sound K (events bs) := by
  induction bs generalizing before with
  | nil => intro u hu; contradiction
  | cons b rest ih =>
    intro u hu
    rcases List.mem_append.mp (show Entry.attempt u ∈ b.entries ++ events rest from hu) with a | a
    · exact (h.1 u a).1
    · exact ih h.2 u a

theorem origin {before bs K u} (h : Supported K before bs) (hit : Entry.attempt u ∈ events bs) :
    ∃ left b right, bs = left ++ b :: right ∧ Entry.attempt u ∈ b.entries ∧
      ∃ prev ∈ before ++ left, prev.header u.kind = some (u.packet.digest nodeRoot) := by
  induction bs generalizing before with
  | nil => contradiction
  | cons b rest ih =>
    rcases List.mem_append.mp (show Entry.attempt u ∈ b.entries ++ events rest from hit) with a | a
    · refine ⟨[],b,rest,rfl,a,?_⟩
      rw [List.append_nil]
      exact (h.1 u a).2
    · obtain ⟨left,blk,right,split,found,whereFrom⟩ := ih h.2 a
      refine ⟨b :: left,blk,right,by simp only [split,List.cons_append],found,?_⟩
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using whereFrom

structure Checked (K : Hash) (v : View) : Prop where
  index : v.aligned
  prior : Supported K [] v.blocks

theorem checkedAfter {K v mode stem discard fresh}
    (h : Checked K v) (legal : Legal v stem discard mode)
    (accepted : mode ≠ .abort → Incoming v K stem [] fresh) :
    Checked K (v.replace stem discard fresh mode) := by
  refine ⟨alignedAfter h.index legal fresh, ?_⟩
  by_cases cancel : mode = .abort
  · subst mode; exact h.prior
  have chose : (v.replace stem discard fresh mode).blocks = stem ++ fresh := by
    cases mode <;> first | rfl | contradiction
  have old := h.prior
  rw [legal.1,supportedAppend] at old
  have more := incomingRoots h.index legal.1 legal.2.1 (accepted cancel)
  rw [chose,supportedAppend]
  exact ⟨old.1,by simpa only [List.append_nil,List.nil_append] using more⟩

inductive Replacements (K : Hash) (initial : View) : View → Prop
  | start : Replacements K initial initial
  | step {v stem discard fresh mode}
      (steps : Replacements K initial v)
      (legal : Legal v stem discard mode)
      (accepted : mode ≠ .abort → Incoming v K stem [] fresh) :
      Replacements K initial (v.replace stem discard fresh mode)

theorem checkedAlways {K v w} (h : Checked K v) (steps : Replacements K v w) : Checked K w := by
  induction steps with
  | start => exact h
  | step _ legal accepted ih => exact checkedAfter ih legal accepted

theorem retainedOrigin {K v w s u} (h : Checked K v) (steps : Replacements K v w)
    (win : u ∈ (w.result s).2) :
    Verified K u ∧ ∃ left b right, w.blocks = left ++ b :: right ∧ Entry.attempt u ∈ b.entries ∧
      ∃ prev ∈ left, prev.header u.kind = some (u.packet.digest nodeRoot) := by
  have branch := (checkedAlways h steps).prior
  exact ⟨verifiedWin (supportedSound branch) win,origin branch (retainedAttempt win)⟩

-- The bound follows the currently selected history, not a union of the
-- winning receipts that may once have been seen on conflicting tips.
theorem oneAfterReorg {K v w s} (h : Checked K v) (steps : Replacements K v w)
    (a : Input) (stable : Stable (a.slot K) s (events w.blocks)) :
    Spend.used s (a.slot K) + (uses a (w.result s).2).length ≤ 1 :=
  onePerOpening a (supportedSound (checkedAlways h steps).prior) stable

theorem noReleaseAfterReorg {K v w s x m} {a : Input}
    (h : Checked K v) (steps : Replacements K v w)
    (stable : Stable (a.slot K) s (events w.blocks))
    (revoked : HasLog a s (events w.blocks) nodeRevoke x m) :
    ¬ ∃ y n, HasLog a s (events w.blocks) nodeRelease y n :=
  revokeRulesOutRelease (supportedSound (checkedAlways h steps).prior) stable revoked

end Ghost.Opening
#print axioms Ghost.Opening.inHistory
#print axioms Ghost.Opening.selectedRoot
#print axioms Ghost.Opening.replayAppend
#print axioms Ghost.Opening.branchState
#print axioms Ghost.Opening.alignedAfter
#print axioms Ghost.Opening.supportedAppend
#print axioms Ghost.Opening.incomingRoots
#print axioms Ghost.Opening.supportedSound
#print axioms Ghost.Opening.origin
#print axioms Ghost.Opening.checkedAfter
#print axioms Ghost.Opening.checkedAlways
#print axioms Ghost.Opening.retainedOrigin
#print axioms Ghost.Opening.oneAfterReorg
#print axioms Ghost.Opening.noReleaseAfterReorg
