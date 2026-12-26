import RevisionEvidence

namespace Ghost.VMRevisions

open Ghost.Rollback (Database Entry Journal View Ledger Edit dirtied record unrecord put applyEdit
  rewind replayPrefix revert)
open Ghost.VMCalls (Work execute)

-- Ordinary journaled execution. Explicit dirty marks outside the journal
-- are excluded, but all entry constructors and all nested scopes are covered.
def mass (es : List Entry) (a : Nat) : Int :=
  (es.filter (fun e => decide (dirtied e = some a))).length

def Counted (j : Journal) : Prop := ∀ a, j.ledger.dirties a = mass j.entries a

theorem massAppend (xs ys : List Entry) (a : Nat) :
    mass (xs ++ ys) a = mass xs a + mass ys a := by
  simp [mass]

theorem massOne (e : Entry) (a : Nat) :
    mass [e] a = if dirtied e = some a then 1 else 0 := by
  by_cases h : dirtied e = some a <;> simp [h,mass]

theorem recorded {j : Journal} (ok : Counted j) (e : Entry) (v : View) :
    Counted (record j e v) := by
  unfold Counted at ok
  intro a
  cases h : dirtied e with
  | none => simp [record,h,massAppend,massOne,ok]
  | some b =>
    by_cases eq : a = b
    · subst a; simp [record,h,massAppend,massOne,put,ok]
    · simp [record,h,massAppend,massOne,put,ok,eq,Ne.symm eq]

theorem edited {j : Journal} (ok : Counted j) (x : Edit) : Counted (applyEdit j x) := by
  unfold applyEdit
  split
  · exact ok
  · exact recorded ok _ _

theorem unrecorded (l : Ledger) (e : Entry) (a : Nat) :
    (unrecord l e).dirties a + mass [e] a = l.dirties a := by
  cases h : dirtied e with
  | none => simp [unrecord,h,massOne]
  | some b =>
    by_cases eq : a = b
    · subst a; simp [unrecord,h,massOne,put]
    · simp [unrecord,h,massOne,put,eq,Ne.symm eq]

theorem reversed (l : Ledger) (xs : List Entry) (a : Nat) :
    (xs.reverse.foldl unrecord l).dirties a + mass xs a = l.dirties a := by
  induction xs with
  | nil => simp [mass]
  | cons e xs ih =>
    have split : mass (e :: xs) a = mass [e] a + mass xs a := massAppend [e] xs a
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,split,
      ← Int.add_assoc,unrecorded]
    exact ih

theorem rewound {j : Journal} (ok : Counted j) (cut : Nat) : Counted (rewind j cut) := by
  intro a
  unfold rewind
  rw [replayPrefix _ _ _ _ (Nat.le_refl _),List.take_length]
  change ((j.entries.drop cut).reverse.foldl unrecord j.ledger).dirties a = mass (j.entries.take cut) a
  have split := massAppend (j.entries.take cut) (j.entries.drop cut) a
  rw [List.take_append_drop] at split
  have compare := (reversed j.ledger (j.entries.drop cut) a).trans ((ok a).trans split)
  omega

theorem rolledBack {s t : Database} (ok : Counted s.journal) {id : Nat}
    (back : revert s id = some t) : Counted t.journal := by
  unfold revert at back
  dsimp only at back
  split at back
  · contradiction
  · cases back; exact rewound ok _

theorem counted {s t : Database} (ok : Counted s.journal) {w : Work}
    (ran : execute s w = some t) : Counted t.journal := by
  induction w generalizing s t with
  | skip => cases ran; exact ok
  | edit x => cases ran; exact edited ok x
  | pair x y left right =>
    obtain ⟨mid,first,last⟩ := Option.bind_eq_some_iff.mp ran
    exact right (left ok first) last
  | scope failed w ih =>
    obtain ⟨mid,first,last⟩ := Option.bind_eq_some_iff.mp ran
    have countedMid := ih (s := (Rollback.snapshot s).2) ok first
    split at last
    · exact rolledBack countedMid last
    · cases last; exact countedMid

theorem retained {s t : Database} (ok : Counted s.journal) {id : Nat} {accepted : Bool}
    (back : (if accepted then some s else revert s id) = some t) : Counted t.journal := by
  split at back
  · cases back; exact ok
  · exact rolledBack ok back

open Ghost.VMStateful (Trial Request Run)
open Ghost.Rollback (project Reference)

theorem seedCounts (t : Trial) : Counted (seed t).current :=
  counted (s := project (original t)) (t := project (seed t)) (w := prelude t) (fun _ => rfl) rfl

theorem checkpoints {d : Request} {r : Reference} {tr : Run} {a b c e f g h : Database}
    (ok : Counted r.current) (stages : Executed d r tr a b c e f g h) :
    Counted a.journal ∧ Counted b.journal ∧ Counted c.journal ∧ Counted e.journal ∧
    Counted f.journal ∧ Counted g.journal ∧ Counted h.journal := by
  have aOk : Counted a.journal := by
    exact (show (Rollback.snapshot (project r)).2 = a from congrArg Prod.snd stages.first) ▸
      (show Counted (Rollback.snapshot (project r)).2.journal from ok)
  have bOk := counted aOk stages.debit
  have cOk := counted bOk stages.delivery
  have eOk := counted cOk stages.edits
  have fOk := retained eOk stages.inner
  have gOk := counted fOk stages.tail
  exact ⟨aOk,bOk,cOk,eOk,fOk,gOk,retained gOk stages.outer⟩

def Atom.owner : Atom → Option Nat
  | .balance a _ | .nonce a _ | .store a _ _ => some a
  | _ => none

def tally (es : List Atom) (a : Nat) : Int :=
  (es.filter (fun e => decide (e.owner = some a))).length

theorem recount (es : List Entry) (a : Nat) (known : Atom.other ∉ es.map projectEntry) :
    tally (es.map projectEntry) a = mass es a := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.mem_cons,not_or] at known
    have same : (projectEntry e).owner = dirtied e := by
      cases e <;> first | rfl | exact False.elim (known.1 rfl)
    unfold tally mass at ih ⊢
    simp only [List.map_cons,List.filter_cons,same]
    specialize ih known.2
    split
    · rw [List.length_cons,List.length_cons]
      omega
    · exact ih

def Point.correct (d : Request) (s : Point) :=
  s.payer = tally s.entries d.p.context.sender ∧
  s.caller = tally s.entries d.a ∧ s.target = tally s.entries d.b

theorem checkPoint {db : Database} {d : Request} (ok : Counted db.journal)
    (known : Atom.other ∉ (snapshot d db).entries) : (snapshot d db).correct d := by
  have any (a : Nat) := (ok a).trans (recount db.journal.entries a known).symm
  exact ⟨any _,any _,any _⟩

def points (j : Series) := [j.initial,j.charged,j.entering,j.attempted,j.returned,j.finishing,j.final]

theorem knownEntries : samples.all (fun item => (points item.2).all
    (fun p => !p.entries.contains .other)) = true := by decide +kernel

theorem observedDirties {i : Nat} {name : String} {j : Series}
    (seen : samples[i]? = some (name,j)) :
    ∃ t tr, VMStateful.observed[i]? = some t ∧ Paired t tr j ∧
      ∀ p ∈ points j, p.correct (t.request tr) := by
  obtain ⟨t,tr,row,_,pair⟩ := indexed seen
  refine ⟨t,tr,row,pair,?_⟩
  have known := List.all_eq_true.mp knownEntries _ (List.mem_of_getElem? seen)
  obtain ⟨a,b,c,e,f,g,h,stages,_,same⟩ := correspondence pair
  obtain ⟨ha,hb,hc,he,hf,hg,hh⟩ := checkpoints (seedCounts t) stages
  intro p member
  have all : Atom.other ∉ p.entries := by
    have none := List.all_eq_true.mp known _ member
    simpa using none
  rw [same] at member
  simp only [points,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkPoint ha all
  · exact checkPoint hb all
  · exact checkPoint hc all
  · exact checkPoint he all
  · exact checkPoint hf all
  · exact checkPoint hg all
  · exact checkPoint hh all

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.massAppend
#print axioms Ghost.VMRevisions.massOne
#print axioms Ghost.VMRevisions.recorded
#print axioms Ghost.VMRevisions.edited
#print axioms Ghost.VMRevisions.unrecorded
#print axioms Ghost.VMRevisions.reversed
#print axioms Ghost.VMRevisions.rewound
#print axioms Ghost.VMRevisions.rolledBack
#print axioms Ghost.VMRevisions.counted
#print axioms Ghost.VMRevisions.retained
#print axioms Ghost.VMRevisions.seedCounts
#print axioms Ghost.VMRevisions.checkpoints
#print axioms Ghost.VMRevisions.recount
#print axioms Ghost.VMRevisions.checkPoint
#print axioms Ghost.VMRevisions.knownEntries
#print axioms Ghost.VMRevisions.observedDirties
