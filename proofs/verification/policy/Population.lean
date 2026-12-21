import Ledger

namespace Ghost.Escrow

-- A finite list is an accounting device for the distinct occupied
-- markers. The node addresses each slot directly.
structure Entry where
  marker : Nat
  slot : Slot

abbrev Slots := List Entry

def reserve (xs : Slots) := (xs.map fun i => i.slot.remaining).sum
def keys (xs : Slots) := xs.map (·.marker)
def value (b : Book) := b.incoming - b.outgoing + b.held

structure Backed (xs : Slots) (b : Book) : Prop where
  fits : b.fits
  covered : b.outgoing ≤ b.incoming
  exactReserve : b.held = reserve xs
  unique : (keys xs).Nodup
  valid : ∀ i ∈ xs, Valid i.slot

-- A kept transition records external deposits, payments, debits and
-- losses. A recommit stays inside the combined hidden and escrow ledger.
inductive Change : Slots → Book → Slots → Book → Nat → Nat → Prop
  | deposit (xs) (b : Book) (n) (room : b.incoming + n < 2^256) :
      Change xs b xs {b with incoming := b.incoming+n} n 0
  | lock {xs} {b : Book} {marker s} (fresh : marker ∉ keys xs) (v : Valid (initial s))
      (coverage : b.outgoing + s.locked ≤ b.incoming) (room : b.held + s.locked < 2^256) :
      Change xs b (⟨marker,initial s⟩::xs) (enter b s) 0 0
  | apply {pre suf : Slots} {b : Book} {marker s r}
      (accepted : enabled s r) (room : b.incoming + r.returned < 2^256) :
      Change (pre ++ ⟨marker,s⟩ :: suf) b
        (pre ++ ⟨marker,step s r⟩ :: suf) (post b s r) 0
        (r.payout + r.charge + Request.lost s r)
  | refused (xs b) : Change xs b xs b 0 0

variable {xs ys zs : Slots} {b c d : Book} {inflow outflow : Nat}

theorem reservePart (pre suf : Slots) (marker s) :
    reserve (pre ++ ⟨marker,s⟩ :: suf) = reserve pre + (s.remaining + reserve suf) := by
  simp [reserve]

theorem fullBacking (a : Backed xs b) (h : Change xs b ys c inflow outflow) :
    Backed ys c := by
  have totals := a.fits
  have funded := a.covered
  have slots := a.exactReserve
  have distinct := a.unique
  have valid := a.valid
  unfold Book.fits at totals
  cases h with
  | refused => exact a
  | deposit xs b n room =>
    refine ⟨⟨room,totals.2⟩,?_,slots,distinct,valid⟩
    exact Nat.le_trans funded (Nat.le_add_right _ _)
  | @lock xs b k s fresh v cover room =>
    refine ⟨⟨totals.1,Nat.lt_of_le_of_lt cover totals.1,room⟩,cover,?_,?_,?_⟩
    · simp only [enter,reserve,List.map_cons,List.sum_cons,initial] at slots ⊢
      omega
    · exact List.nodup_cons.mpr ⟨fresh,distinct⟩
    · intro i member
      rcases List.mem_cons.mp member with rfl | later
      · exact v
      · exact valid _ later
  | @apply pre suf b marker s r accepted room =>
    refine ⟨⟨room,totals.2.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) totals.2.2⟩,
      Nat.le_trans funded (Nat.le_add_right _ _),?_,?_,?_⟩
    · rw [reservePart] at slots
      have remaining := (effects accepted).remaining
      rw [reservePart]
      simp only [post]
      omega
    · simpa only [keys,List.map_append,List.map_cons] using distinct
    · intro i member
      rcases List.mem_append.mp member with prior | rest
      · exact valid _ (List.mem_append_left _ prior)
      rcases List.mem_cons.mp rest with rfl | later
      · exact preserved (valid _ (List.mem_append_right _ List.mem_cons_self)) accepted
      · exact valid _ (List.mem_append_right _ (List.mem_cons_of_mem _ later))

theorem reserveSufficient {pre suf : Slots} {k s r}
    (a : Backed (pre ++ ⟨k,s⟩ :: suf) b) (accepted : enabled s r) :
    r.amount s ≤ b.held := by
  have slots := a.exactReserve
  rw [reservePart] at slots
  have budget := accepted.2.1
  omega

theorem conserved (a : Backed xs b) (h : Change xs b ys c inflow outflow) :
    value c + outflow = value b + inflow := by
  have funded := a.covered
  unfold value
  cases h with
  | refused => rfl
  | deposit => simp only; omega
  | lock => simp only [enter]; omega
  | @apply pre suf b k s r accepted _ =>
    have backed := reserveSufficient a accepted
    have split := requestSplit s r
    simp only [post]
    omega

inductive History : Slots → Book → Slots → Book → Nat → Nat → Prop
  | empty (xs b) : History xs b xs b 0 0
  | more {xs b ys c zs d i j m n} (first : Change xs b ys c i j)
      (rest : History ys c zs d m n) : History xs b zs d (i+m) (j+n)

theorem allSlots (a : Backed xs b) (h : History xs b ys c inflow outflow) :
    Backed ys c ∧ value c + outflow = value b + inflow := by
  induction h with
  | empty => exact ⟨a,rfl⟩
  | more first _ ih =>
    obtain ⟨covered,late⟩ := ih (fullBacking a first)
    have early := conserved a first
    exact ⟨covered,by omega⟩

theorem emptyBooks : Backed [] ⟨0,0,0⟩ :=
  ⟨by unfold Book.fits; decide, Nat.le_refl _, rfl, List.nodup_nil, by simp⟩

theorem fromZero (h : History [] ⟨0,0,0⟩ ys c inflow outflow) :
    c.held = reserve ys ∧ c.outgoing ≤ c.incoming ∧ (keys ys).Nodup ∧
      (c.incoming - c.outgoing) + reserve ys + outflow = inflow ∧ outflow ≤ inflow := by
  obtain ⟨valid,eq⟩ := allSlots emptyBooks h
  have total := valid.exactReserve
  simp only [value] at eq
  exact ⟨total,valid.covered,valid.unique,by omega,by omega⟩

-- Every seen marker stays occupied, including after its slot closes.
theorem remember (h : Change xs b ys c inflow outflow) {marker}
    (present : marker ∈ keys xs) : marker ∈ keys ys := by
  cases h with
  | refused | deposit => exact present
  | lock => exact List.mem_cons_of_mem _ present
  | apply => simpa only [keys,List.map_append,List.map_cons] using present

theorem neverFresh (h : History xs b ys c inflow outflow) {marker}
    (present : marker ∈ keys xs) : marker ∈ keys ys := by
  induction h with
  | empty => exact present
  | more first _ ih => exact ih (remember first present)

end Ghost.Escrow

#print axioms Ghost.Escrow.reservePart
#print axioms Ghost.Escrow.fullBacking
#print axioms Ghost.Escrow.reserveSufficient
#print axioms Ghost.Escrow.conserved
#print axioms Ghost.Escrow.allSlots
#print axioms Ghost.Escrow.emptyBooks
#print axioms Ghost.Escrow.fromZero
#print axioms Ghost.Escrow.remember
#print axioms Ghost.Escrow.neverFresh
