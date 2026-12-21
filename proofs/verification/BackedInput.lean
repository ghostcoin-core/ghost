import Books

/- Recover the value actually debited at the original deposit. The
   opening's fingerprint is derived from its carried fields. The deposit
   supplies a fingerprint and a value, not an assumed matching opening. -/
namespace Ghost.Opening
open Journal

def depositFields (k : Kind) (fp : Digest) (v : Nat) :=
  match k with
  | .coinV2 => nodeCoinTag ++ nodeCoinKind ++ digestList fp ++ encoded v
  | .dataV2 => nodeDataTag ++ nodeDataKind ++ encoded nodeReserve ++ digestList fp

theorem depositMessage (K : Hash) (k : Kind) (fp : Digest) (v : Nat) :
    nodeLeaf K k fp v = K (depositFields k fp v) := by cases k <;> rfl

theorem backedOpening {K a o fp}
    (canon : Input.canonical a) (range : (Terms.locked o a.kind) < 256^32)
    (bind : Agrees K (a.message K) (depositFields a.kind fp (o.locked a.kind)))
    (same : a.commitment K = nodeLeaf K a.kind fp (o.locked a.kind)) :
    K a.fp = fp ∧ a.value = o.locked a.kind := by
  rw [commitmentMessage,depositMessage] at same
  have eq := bind same
  unfold Input.message depositFields at eq
  unfold Input.canonical at canon
  cases e : a.kind with
  | coinV2 =>
    rw [e] at eq canon range
    have halves := List.append_inj eq
      (by simp only [List.length_append,digestList,vector,List.length_ofFn])
    exact ⟨digestEq (List.append_cancel_left halves.1),sameAmount canon range halves.2⟩
  | dataV2 =>
    rw [e] at eq canon
    exact ⟨digestEq (List.append_cancel_left eq),canon⟩

def originalLeaf (K : Hash) (o : Terms) (k : Kind) (fp : Digest) :=
  nodeLeaf K k fp (o.locked k)

structure Funded (K : Hash) (o : Terms) (fp : Digest) (u : Use)
    (place : Location) (path : Path) : Prop where
  member : MemberRows K u
  valid : place.valid
  position : path.pos nodeDepth = place.position
  matchesIndex : u.path.pos nodeDepth = place.position
  sizes : Sized path nodeDepth
  root : path.fold K (treeDomain u.kind) (originalLeaf K o u.kind fp) nodeDepth =
    u.packet.digest nodeRoot
  paths : PathBinding K (treeDomain u.kind) nodeDepth path u.path
    (originalLeaf K o u.kind fp) (u.input.commitment K)
  range : o.locked u.kind < 256^32
  binds : Agrees K (u.input.message K) (depositFields u.kind fp (o.locked u.kind))

theorem fundedBudget {K o fp u place path} (h : Funded K o fp u place path) :
    K u.input.fp = fp ∧ u.input.value = o.locked u.kind ∧ u.gross = o.locked u.kind := by
  have root := h.root.trans (memberRoot h.member)
  have eq := equalLeaf h.sizes (traceSized _ _ _ _) h.paths
    (h.position.trans h.matchesIndex.symm) root
  have base := backedOpening (o := o) (canonicalInput h.member.proof) h.range h.binds eq.symm
  exact ⟨base.1,base.2,(budget h.member.proof).1.trans base.2⟩

theorem openDeposit {K w f xs r a fp u path}
    (ok : Call.Checked K w (Operation.call a))
    (start : Backed (funds f) xs r) (agree : a.ready f xs)
    (deposit : a.call.request = .deposit u.kind (originalLeaf K a.terms u.kind fp))
    (success : (a.call.execute f).2 = true)
    (link : Funded K a.terms fp u a.call.position path) :
    (funds (a.call.execute f).1).accounts a.terms.sender + u.gross =
    (funds f).accounts a.terms.sender ∧
    (funds (a.call.execute f).1).incoming = (funds f).incoming + u.gross ∧
    K u.input.fp = fp := by
  have change := oneAccount ok start agree a.terms.sender
  have totals := (counterStep ok start agree).1
  simp only [Operation.flow,success,ite_true,deposit,contributed,received,inflow,
    Nat.add_zero] at change totals
  have base := fundedBudget link
  rw [base.2.2]
  exact ⟨change,totals,base.1⟩

end Ghost.Opening
#print axioms Ghost.Opening.depositMessage
#print axioms Ghost.Opening.backedOpening
#print axioms Ghost.Opening.fundedBudget
#print axioms Ghost.Opening.openDeposit
