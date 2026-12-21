import RootCursor

namespace Ghost.Registry

structure Root where
  chain : Nat
  items : List Binding
  snapshot : Nat → Nat

abbrev Verifier := Nat → List Binding → Bool

/-- Root inputs are computed before the first binding runs. The
    independent live-state check is repeated at the point of use. -/
def accept (verify : Verifier) (chain : Nat) (rescue : Bool) (r : Root) (ps : List Payment) :=
  let inputs := ps.map (atRoot r.snapshot)
  r.chain == chain && 0 < r.items.length && r.items.length ≤ 65535 &&
    r.items == inputs && verify chain inputs && scan rescue r.items 0 ps

variable {verify : Verifier} {chain : Nat} {rescue : Bool} {r : Root} {ps : List Payment}

structure Covered (verify : Verifier) (chain : Nat) (rescue : Bool)
    (r : Root) (ps : List Payment) : Prop where
  network : r.chain = chain
  nonempty : 0 < ps.length
  count : ps.length ≤ 65535
  payload : r.items = ps.map Payment.carried
  attested : verify chain r.items = true
  keys : ∀ p ∈ ps, Authorized rescue p ∧ r.snapshot p.carried.account = p.recorded

theorem carrier (good : audited rescue ps) : ps.map node = ps.map Payment.carried := by
  exact List.map_congr_left (fun p mem => (good p mem).1.symm)

theorem snapshotEq {snap : Nat → Nat} :
    ps.map (atRoot snap) = ps.map node ↔ ∀ p ∈ ps, snap p.carried.account = p.recorded := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.cons.injEq,ih]
    have eq : atRoot snap p = node p ↔ snap p.carried.account = p.recorded := by
      simp [atRoot,node]
    rw [eq]
    simp

theorem coverage : accept verify chain rescue r ps = true ↔ Covered verify chain rescue r ps := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,fromStart]
  constructor
  · rintro ⟨⟨⟨⟨⟨net,nz⟩,bound⟩,root⟩,proof⟩,actual,ok⟩
    rw [actual,List.length_map] at nz bound
    rw [←root] at proof
    have eq := snapshotEq.mp (root.symm.trans actual)
    exact ⟨net,nz,bound,actual.trans (carrier ok),proof,fun p mem => ⟨ok _ mem,eq p mem⟩⟩
  · intro ok
    have valid : audited rescue ps := fun p mem => (ok.keys p mem).1
    have actual := ok.payload.trans (carrier valid).symm
    have root : r.items = ps.map (atRoot r.snapshot) :=
      actual.trans (snapshotEq.mpr (fun p mem => (ok.keys p mem).2)).symm
    have size : r.items.length = ps.length := by rw [actual,List.length_map]
    exact ⟨⟨⟨⟨⟨ok.network,by rw [size];exact ok.nonempty⟩,by rw [size];exact ok.count⟩,
      root⟩,by rw [←root];exact ok.attested⟩,actual,valid⟩

theorem forEach (h : accept verify chain rescue r ps = true)
    (i : Nat) (le : i < ps.length) :
    r.items[i]? = some ps[i].carried ∧
    ps[i].carried.key = r.snapshot ps[i].carried.account ∧
    ps[i].carried.key = ps[i].recorded ∧ ps[i].recorded ≠ 0 ∧
    ps[i].carried.message = ps[i].hash ∧ ps[i].declared = ps[i].scheme := by
  have cov := coverage.mp h
  obtain ⟨ok,link⟩ := cov.keys ps[i] (List.getElem_mem le)
  obtain ⟨key,msg⟩ := nodeEq.mp ok.1
  exact ⟨by rw [cov.payload,List.getElem?_map,List.getElem?_eq_getElem le];rfl,
    (link.trans key).symm,key.symm,ok.2.1,msg,ok.2.2.1⟩

theorem changedKey (p : Payment) (inBlock : p ∈ ps)
    (changed : r.snapshot p.carried.account ≠ p.recorded) :
    accept verify chain rescue r ps = false := by
  cases h : accept verify chain rescue r ps
  · rfl
  exact False.elim (changed (((coverage.mp h).keys p inBlock).2))

theorem atMostOne {other : Root} (one : accept verify chain rescue r ps = true)
    (two : accept verify chain rescue other ps = true) :
    r.chain = other.chain ∧ r.items = other.items := by
  have a := coverage.mp one
  have b := coverage.mp two
  exact ⟨a.network.trans b.network.symm,a.payload.trans b.payload.symm⟩

end Ghost.Registry

#print axioms Ghost.Registry.carrier
#print axioms Ghost.Registry.snapshotEq
#print axioms Ghost.Registry.coverage
#print axioms Ghost.Registry.forEach
#print axioms Ghost.Registry.changedKey
#print axioms Ghost.Registry.atMostOne
