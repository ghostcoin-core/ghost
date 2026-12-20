import Identity

/- Spending a particular successor requires its original position plus
   an authenticated path against the later accepted root. Matching the
   numerical value alone does not identify a coin. -/
namespace Ghost.Opening

structure Location where
  tree : Nat
  position : Nat

def Location.global (p : Location) := p.tree * 2^nodeDepth + p.position

def Location.valid (p : Location) :=
  p.tree ≤ 255 ∧ p.position < 2^nodeDepth ∧ p.global ≤ nodeMaxGlobalPosition

theorem locationFormat {p : Location} (valid : p.valid) :
    p.global ≠ nodeNoGlobalPosition ∧ p.global / 2^32 = p.tree ∧ p.global % 2^32 = p.position ∧
    p.tree < 2^32 ∧ p.position < 2^32 := by
  unfold Location.valid Location.global nodeDepth nodeMaxGlobalPosition at valid
  unfold Location.global nodeDepth nodeNoGlobalPosition
  omega

theorem locationUnique {p q : Location} (a : p.valid) (b : q.valid) (same : p.global = q.global) :
    p = q := by
  have left := locationFormat a
  have right := locationFormat b
  rw [same] at left
  have trees := left.2.1.symm.trans right.2.1
  have pos := left.2.2.1.symm.trans right.2.2.1
  cases p; cases q
  simp only at trees pos
  simp [trees,pos]

structure ChangeRecord where
  place : Location
  leaf : Digest
  marker : Spend.Word
  appended : Nat

-- The same append result supplies the receipt and the marker entry.
def record (u : Use) (place : Location) : ChangeRecord :=
  ⟨place, u.packet.digest nodeRemainder, u.packet.marker, place.global⟩

theorem recordMatches {K u place} (h : OutputRows K u) (valid : Location.valid place) :
    (record u place).marker = u.win.marker ∧
    (record u place).leaf = u.successor.commitment K ∧
    (record u place).appended ≠ nodeNoGlobalPosition ∧
    (record u place).appended / 2^32 = place.tree ∧
    (record u place).appended % 2^32 = place.position :=
  ⟨rfl, (actualChange h).1, (locationFormat valid).1,
   (locationFormat valid).2.1, (locationFormat valid).2.2.1⟩

-- A selected-branch history must authenticate the earlier record against
-- the tree and root used later. The tree number is external to a path.
-- No equality of private amounts, fingerprints or openings is supplied.
structure Follow (K : Hash) (first next : Use) (place : Location) (tree : Nat) (atRoot : Path) : Prop where
  output : OutputRows K first
  member : MemberRows K next
  ordinary : next.action = .coin
  network : first.packet.network = next.packet.network
  stored : place.valid
  snapshot : atRoot.pos nodeDepth = place.position
  sizes : Sized atRoot nodeDepth
  current : atRoot.fold K nodeCoinTree (record first place).leaf nodeDepth =
    next.packet.digest nodeRoot
  reference : (Location.mk tree (next.path.pos nodeDepth)).valid
  indexed : (record first place).appended = (Location.mk tree (next.path.pos nodeDepth)).global
  paths : PathBinding K nodeCoinTree nodeDepth atRoot next.path (record first place).leaf
    (next.input.commitment K)
  binds : OpeningBinding K first.successor next.input

theorem consumesChange {K u v place tree path} (h : Follow K u v place tree path) :
    tree = place.tree ∧ v.path.pos nodeDepth = place.position ∧
    v.input.commitment K = (record u place).leaf ∧
    v.input = u.successor ∧ v.input.value = u.change := by
  have loc := locationUnique h.stored h.reference h.indexed
  have idx : tree = place.tree := congrArg Location.tree loc.symm
  have pos : v.path.pos nodeDepth = place.position := congrArg Location.position loc.symm
  have root := h.current.trans (memberRoot h.member)
  have kind : v.kind = .coinV2 := by simp [Use.kind, h.ordinary]
  rw [kind] at root
  have exactLeaf := equalLeaf h.sizes (traceSized _ _ _ _) h.paths (h.snapshot.trans pos.symm) root
  have same := sameOpening (canonicalChange h.output) (canonicalInput h.member.proof)
    h.network (show u.successor.kind = v.input.kind from kind.symm) h.binds
    ((actualChange h.output).1.symm.trans exactLeaf)
  exact ⟨idx, pos, exactLeaf.symm, same.symm, (congrArg Input.value same.symm).trans
    (actualChange h.output).2.symm⟩

-- Each new step has to supply the record, path and proof equations for
-- that step. Arbitrarily many spends of fresh successors telescope.
inductive Chain (K : Hash) : Use → Nat → Nat → Nat → Prop
  | last {u} (valid : OutputRows K u) : Chain K u u.packet.out u.packet.fee u.change
  | more {u v place tree path paid fees rest}
      (link : Follow K u v place tree path) (tail : Chain K v paid fees rest) :
      Chain K u (u.packet.out + paid) (u.packet.fee + fees) rest

theorem coinStep {K u} (h : OutputRows K u) :
    u.input.value = u.packet.out + u.change + u.packet.fee := by
  have kind : u.kind = .coinV2 := by simp [Use.kind, h.action]
  simp only [Use.input, Use.change, kind]
  exact (coinValue h.proof).2.2.2.2

theorem changeBudget {K u paid fees rest} (h : Chain K u paid fees rest) :
    u.input.value = paid + fees + rest := by
  induction h with
  | last valid =>
    have value := coinStep valid
    omega
  | more link _ ih =>
    have current := coinStep link.output
    have follows := (consumesChange link).2.2.2.2
    omega

end Ghost.Opening
#print axioms Ghost.Opening.locationFormat
#print axioms Ghost.Opening.locationUnique
#print axioms Ghost.Opening.recordMatches
#print axioms Ghost.Opening.consumesChange
#print axioms Ghost.Opening.coinStep
#print axioms Ghost.Opening.changeBudget
