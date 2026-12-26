import CoinLinks

namespace Ghost.CoinRecovery
open Ghost.Recovery

-- A spend log omits the zero sentinel at index 0. The linked leaves
-- below keep it, as does the length passed to Trial.keep.
abbrev Ledger := List (Nat × Nat)

def spent (log : Ledger) (key : Nat) : Bool :=
  key != 0 && log.any (fun row => row.1 == key)

theorem spendIff (log : Ledger) (key : Nat) :
    spent log key = true ↔ key ≠ 0 ∧ ∃ position, (key,position) ∈ log := by
  simp [spent]

theorem spendThroughTip (prior tail : Ledger) (key : Nat) :
    spent (prior ++ tail) key = (spent prior key || spent tail key) := by
  simp only [spent,List.any_append,Bool.and_or_distrib_left]

structure MarkerLeaf where
  value : Nat
  nextValue : Nat
  nextIndex : Nat
  appended : Nat -- ignored for the sentinel
  deriving DecidableEq, Inhabited

abbrev Leaves := List MarkerLeaf
abbrev LowIndex := List Nat → Nat → Nat

def projectLeaf (leaf : MarkerLeaf) := (leaf.value,leaf.appended)

def entries (s : Leaves) : Ledger := (s.map projectLeaf).drop 1

def inserted (s : Leaves) (i key pos : Nat) : Leaves :=
  let old := s[i]?.getD default
  s.set i { old with nextValue := key, nextIndex := s.length } ++
    [⟨key,old.nextValue,old.nextIndex,pos⟩]

-- After removal the predecessor lookup is over the surviving keys.
-- No ordering property is required for this inverse, only a deterministic
-- in-bounds lookup on the same keys. BTreeMap provides that lookup in Rust.
def undo (low : LowIndex) (s : Leaves) : Leaves :=
  match s.getLast? with
  | none => []
  | some leaf =>
    let rest := s.dropLast
    let i := low (rest.map MarkerLeaf.value) leaf.value
    let old := rest[i]?.getD default
    rest.set i { old with nextValue := leaf.nextValue, nextIndex := leaf.nextIndex }

private theorem sameProjection {s : Leaves} {i : Nat} (ok : i < s.length)
    (f : MarkerLeaf → α) (a : MarkerLeaf) (eq : f a = f s[i]) :
    (s.set i a).map f = s.map f := by
  have h : i < (s.map f).length := by simpa using ok
  rw [List.map_set,eq,← List.getElem_map (f := f) (l := s) (h := h),List.set_getElem_self]

theorem insertEntries {s : Leaves} {i : Nat} (ok : i < s.length) (key pos : Nat) :
    entries (inserted s i key pos) = entries s ++ [(key,pos)] := by
  unfold entries inserted
  simp only [List.getElem?_eq_getElem ok,Option.getD_some,List.map_append,List.map_singleton]
  rw [sameProjection ok projectLeaf _ (by rfl),List.drop_append_of_le_length (by simp; omega)]
  rfl

theorem undoInsert (low : LowIndex) (s : Leaves) (key pos : Nat)
    (ok : low (s.map MarkerLeaf.value) key < s.length) :
    undo low (inserted s (low (s.map MarkerLeaf.value) key) key pos) = s := by
  unfold inserted undo
  simp only [List.getElem?_eq_getElem ok,Option.getD_some,List.getLast?_concat,
    List.dropLast_append_cons,List.dropLast_singleton,List.append_nil]
  rw [sameProjection ok MarkerLeaf.value _ (by rfl),List.getElem?_set_self ok]
  simp only [Option.getD_some,List.set_set]
  exact List.set_getElem_self ok

-- One constructor per successful marker insertion. Unrelated public
-- processing makes no leaf changes and therefore needs no step.
inductive Appends (low : LowIndex) (base : Leaves) : Ledger → Leaves → Prop where
  | nil : Appends low base [] base
  | step {log s key pos} :
    Appends low base log s →
    low (s.map MarkerLeaf.value) key < s.length →
    Appends low base (log ++ [(key,pos)]) (inserted s (low (s.map MarkerLeaf.value) key) key pos)

variable {low : LowIndex} {base s : Leaves} {log : Ledger}

theorem ledgerExact (h : Appends low base log s) :
    entries s = entries base ++ log ∧ s.length = base.length + log.length := by
  induction h with
  | nil => simp
  | step prev bound ih =>
    rw [insertEntries bound,ih.1]
    simp [inserted,ih.2,Nat.add_assoc]

def undoSteps (low : LowIndex) : Nat → Leaves → Leaves
  | 0, s => s
  | n+1, s => undoSteps low n (undo low s)

def rewindTo (low : LowIndex) (s : Leaves) (keep : Nat) :=
  undoSteps low (s.length - keep) s

theorem undoTrial (h : Appends low base log s) :
    rewindTo low s base.length = base := by
  unfold rewindTo
  rw [(ledgerExact h).2,Nat.add_sub_cancel_left]
  induction h with
  | nil => rfl
  | step _ bound ih =>
    simp only [List.length_append,List.length_singleton,undoSteps,undoInsert low _ _ _ bound]
    exact ih

theorem retainPrefix {frozen : Leaves} {tail : Ledger}
    (first : Appends low base log frozen) (rest : Appends low frozen tail s) :
    entries (rewindTo low s (base.length + log.length)) = entries base ++ log := by
  rw [← (ledgerExact first).2,undoTrial rest,(ledgerExact first).1]

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.spendIff
#print axioms Ghost.CoinRecovery.spendThroughTip
#print axioms Ghost.CoinRecovery.insertEntries
#print axioms Ghost.CoinRecovery.undoInsert
#print axioms Ghost.CoinRecovery.ledgerExact
#print axioms Ghost.CoinRecovery.undoTrial
#print axioms Ghost.CoinRecovery.retainPrefix
