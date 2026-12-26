import AccountLifecycle

namespace Ghost.AccountJournal

-- Go drops a dirty key at zero. Splitting off the exceptional increment
-- is exact because the remaining multiplicity counts the retained entries.
def countFor (a : Address) (xs : List Entry) : Nat :=
  (xs.filter (fun e => nodeAffected e == some a)).length

def counted (j : Journal) : Prop :=
  ∀ a, j.now.counts a = (countFor a j.entries : Int)

theorem dropCounts (e : Entry) (start after : Ledger) (ok : nodeReverse e start = some after)
    (a : Address) :
    after.counts a + (countFor a [e] : Int) = start.counts a := by
  cases undo : nodeUndo start.state e with
  | none => simp [nodeReverse,undo] at ok
  | some v =>
    simp [nodeReverse,undo] at ok
    subst after
    cases hit : nodeAffected e with
    | none => simp [nodeCount,hit,countFor]
    | some b =>
      by_cases eq : a = b
      · simp [nodeCount,hit,countFor,alter,eq]
        omega
      simp [nodeCount,hit,countFor,alter,eq,Ne.symm eq]

theorem countAppend (a : Address) (xs ys : List Entry) :
    countFor a (xs ++ ys) = countFor a xs + countFor a ys := by simp [countFor]

theorem reverseCounts (xs : List Entry) (start after : Ledger)
    (ok : xs.foldrM nodeReverse start = some after) (a : Address) :
    after.counts a + (countFor a xs : Int) = start.counts a := by
  induction xs generalizing after with
  | nil =>
    simp at ok
    simp [← ok,countFor]
  | cons e xs ih =>
    rw [List.foldrM_cons] at ok
    cases tail : xs.foldrM nodeReverse start with
    | none => simp [tail] at ok
    | some mid =>
      rw [tail] at ok
      have one := dropCounts e mid after ok a
      have rest := ih mid tail
      rw [show e :: xs = [e] ++ xs from rfl,countAppend]
      omega

theorem countedRewind (j k : Journal) (i : Nat) (ok : nodeRewind j i = some k) :
    counted j ↔ counted k := by
  cases back : (j.entries.drop i).foldrM nodeReverse j.now with
  | none => simp [nodeRewind,back] at ok
  | some restored =>
    simp [nodeRewind,back] at ok
    subst k
    unfold counted
    apply forall_congr'
    intro a
    have count := reverseCounts _ _ _ back a
    have all : countFor a j.entries =
        countFor a (j.entries.take i) + countFor a (j.entries.drop i) := by
      rw [← countAppend, List.take_append_drop]
    dsimp only
    omega

theorem countedFinal (w : Work) (prune : Bool) (ok : counted w.journal) :
    counted (nodeFinal w prune).journal := by
  intro a
  unfold nodeFinal
  dsimp only
  split
  · rfl
  next empty =>
    have nil : w.journal.entries = [] := List.eq_nil_of_length_eq_zero (by omega)
    change w.journal.now.counts a = _
    rw [ok a,nil]

theorem countedStep (before after : DB) (op : Command)
    (ok : counted before.current.journal) (result : nodeStep before op = some after) :
    counted after.current.journal := by
  cases op with
  | write x =>
    obtain rfl := Option.some.inj result
    exact (countedRewind _ _ _ (writeReversible before.current x).restore).mpr ok
  | save =>
    obtain rfl := Option.some.inj result
    exact ok
  | restore id =>
    simp only [nodeStep,nodeRevert] at result
    split at result
    · contradiction
    next =>
      simp only [bind, Option.bind] at result
      split at result
      · contradiction
      next j rewind =>
        obtain rfl := Option.some.inj result
        exact (countedRewind _ _ _ rewind).mp ok
  | finalise prune =>
    obtain rfl := Option.some.inj result
    exact countedFinal _ _ ok

theorem countedRun (before after : DB) (ops : List Command)
    (ok : counted before.current.journal) (result : run nodeStep before ops = some after) :
    counted after.current.journal := by
  induction ops generalizing before with
  | nil =>
    obtain rfl := Option.some.inj result
    exact ok
  | cons x xs ih =>
    rw [run] at result
    cases step : nodeStep before x with
    | none => simp [step] at result
    | some mid =>
      rw [step,Option.bind_some] at result
      exact ih mid (countedStep _ _ _ ok step) result

theorem dirtyHistory (before after : DB) (ops : List Command)
    (ok : counted before.current.journal) (result : run nodeStep before ops = some after)
    (a : Address) :
    nodeDirty after.current a =
      (countFor a after.current.journal.entries : Int) +
        (if a = 3 then (after.current.extra : Int) else 0) ∧ 0 ≤ nodeDirty after.current a := by
  have count := countedRun before after ops ok result a
  simp only [nodeDirty,nodeSpecial,count,true_and]
  split <;> omega

theorem countedEmpty (v : Values) : counted {now := {state := v}} := by
  intro a
  rfl

theorem deleteAfterHistory (v : Values) (n : Nat) (ops : List Command) (db : DB)
    (a : Address) (r : Row) (prune : Bool)
    (result : run nodeStep ⟨⟨⟨{state := v},[]⟩,0⟩,[],n⟩ ops = some db)
    (live : nodeLive db.current.journal.values a = some r) :
    let after := nodeFinal (nodeWrite db.current (.destruct a)) prune
    nodeLive after.journal.values a = none ∧
    nodeBalance (nodeEnsure after.journal a).values a = 0 ∧
    nodeRewind (nodeEnsure after.journal a) after.journal.entries.length = some after.journal :=
  destructFinal _ _ _ _ live (dirtyHistory _ _ ops (countedEmpty v) result a).2

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.dropCounts
#print axioms Ghost.AccountJournal.countAppend
#print axioms Ghost.AccountJournal.reverseCounts
#print axioms Ghost.AccountJournal.countedRewind
#print axioms Ghost.AccountJournal.countedFinal
#print axioms Ghost.AccountJournal.countedStep
#print axioms Ghost.AccountJournal.countedRun
#print axioms Ghost.AccountJournal.dirtyHistory
#print axioms Ghost.AccountJournal.countedEmpty
#print axioms Ghost.AccountJournal.deleteAfterHistory
