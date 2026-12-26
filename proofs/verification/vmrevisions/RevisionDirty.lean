import RevisionEvidence

namespace Ghost.VMRevisions

open Ghost.Rollback (Database Entry Journal View Ledger Edit dirtied record unrecord put applyEdit
  rewind replayPrefix revert)
open Ghost.VMCalls (Work execute)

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

#print axioms Ghost.VMRevisions.retained
#print axioms Ghost.VMRevisions.seedCounts
#print axioms Ghost.VMRevisions.checkpoints
#print axioms Ghost.VMRevisions.recount
#print axioms Ghost.VMRevisions.checkPoint
#print axioms Ghost.VMRevisions.knownEntries
#print axioms Ghost.VMRevisions.observedDirties
