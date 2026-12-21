import ConfirmationCount

namespace Ghost.Best

-- A receipt carries an existing check of its own transaction and outcome.
-- Depth is the number of blocks ABOVE it, not counting its own block.
structure Inclusion where
  network : Nat
  position : Nat
  block : Id

def depth (s : Store) (tail : Path) (network : Nat) (p : Inclusion) :=
  if p.network ≠ network then none
  else if lookup s tail p.position ≠ some p.block then none
  else if p.position ≤ height s tail then some (height s tail - p.position) else none

def settled (s : Store) (tail : Path) (network : Nat) (p : Inclusion) :=
  (depth s tail network p).map (fun n => decide (n ≥ 2))

variable {s : Store} {a b : Path} {network n i : Nat} {p : Inclusion}

theorem depthExact (link : Linked s a) :
    depth s a network p = some n ↔
      p.network = network ∧ s.number p.block = p.position ∧ p.block ∈ a ∧
      n = height s a - p.position := by
  rw [depth]
  by_cases net : p.network = network
  · rw [if_neg (fun ne => ne net)]
    by_cases live : lookup s a p.position = some p.block
    · obtain ⟨number,mem⟩ := (indexed link).mp live
      have ok := belowTip link mem
      rw [if_neg (fun ne => ne live),if_pos (by omega : p.position ≤ height s a)]
      simp only [Option.some.injEq,net,number,mem,true_and,eq_comm]
    · rw [if_pos live]
      have bad := mt (indexed link).mpr live
      simp only [reduceCtorEq]
      exact iff_of_false (fun h => h) (fun h => bad ⟨h.2.1,h.2.2.1⟩)
  · simp [net]

theorem countedDepth (link : Linked s a) (net : p.network = network)
    (known : s.number p.block = p.position) :
    depth s a network p = some n ↔ confirms s a p.block = some (n+1) := by
  rw [depthExact link,confirmsIff link]
  simp [known,net]

theorem dropping (link : Linked s a) (gone : p.block ∉ a) :
    depth s a network p = none ∧ settled s a network p = none := by
  have mismatch : lookup s a p.position ≠ some p.block :=
    fun h => gone ((indexed link).mp h).2
  simp [settled,depth,mismatch]

theorem needsNetwork (s : Store) (a : Path) (wrong : p.network ≠ network) :
    settled s a network p = none := by simp [settled,depth,wrong]

theorem orphansLoseDepth (left : Linked s a) (right : Linked s b)
    (loc : a[i]? = some p.block) (cut : (replacement s a b).keep ≤ i) :
    settled s b network p = none := (dropping right (orphaned left right loc cut)).2

theorem twoAbove (link : Linked s a) :
    settled s a network p = some true ↔ p.network = network ∧
      s.number p.block = p.position ∧ ∃ count ≥ 3, confirms s a p.block = some count := by
  constructor
  · intro h
    unfold settled at h
    cases eq : depth s a network p with
    | none => simp [eq] at h
    | some n =>
      obtain ⟨net,known,_⟩ := (depthExact link).mp eq
      simp [eq] at h
      exact ⟨net,known,n+1,by omega,(countedDepth link net known).mp eq⟩
  · rintro ⟨net,known,k,lower,yes⟩
    have count : confirms s a p.block = some (k-1+1) := by rw [Nat.sub_add_cancel (by omega),yes]
    have hit := (countedDepth link net known).mpr count
    simp [settled,hit,show 2 ≤ k-1 by omega]

end Ghost.Best

#print axioms Ghost.Best.depthExact
#print axioms Ghost.Best.countedDepth
#print axioms Ghost.Best.dropping
#print axioms Ghost.Best.needsNetwork
#print axioms Ghost.Best.orphansLoseDepth
#print axioms Ghost.Best.twoAbove
