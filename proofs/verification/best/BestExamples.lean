import Replacements

namespace Ghost.Best

def covered (start : Nat) := replay.all (checks (store start))

theorem checkedExamples :
    replay.length = 12 ∧ covered 1000 = true ∧ covered 5256000 = true ∧
    covered 4294967629 = true := by decide +kernel

theorem replayed {r : Observation} {h : Nat} (pos : r ∈ replay)
    (ok : covered h = true) :
    Linked (store h) r.old ∧ Child (store h) r.prior r.id ∧
    (admit (store h) r.old r.prior r.id).active = r.best ∧
    (admit (store h) r.old r.prior r.id).change = r.step ∧
    (List.range (r.id+1)).map (confirms (store h) r.best) = r.counts := by
  exact rowValid (s := store h) (r := r) ((List.all_eq_true.mp ok) r pos)

def first := [0,1,2,3,4,5,6]
def short := [0,1,2,7]
def second := [0,1,2,3,4,5,6,8,9,10,11,12]
def startCase := store 5256000
def transfer : Inclusion := ⟨27,5256003,3⟩

theorem replacementDepth :
    confirms startCase first 3 = some 4 ∧ settled startCase first 27 transfer = some true ∧
    confirms startCase short 3 = none ∧ settled startCase short 27 transfer = none ∧
    confirms startCase short 7 = some 1 ∧
    confirms startCase second 7 = none ∧ settled startCase second 27 transfer = some true := by
  decide +kernel

theorem exactWalkCosts :
    (replacement startCase first short).reads = 2 ∧
    (replacement startCase short second).reads = 10 ∧
    (replacement (store 4294967629) first short).reads = 2 ∧
    (replacement (store 4294967629) short second).reads = 10 := by decide +kernel

theorem equalWork :
    score startCase short = startCase.work 11 ∧
    (admit startCase short [0,1,2,3,4,5,6,8,9,10] 11).change = .side ∧
    (admit startCase short [0,1,2,3,4,5,6,8,9,10] 11).reads = 0 := by
  decide +kernel

end Ghost.Best

#print axioms Ghost.Best.checkedExamples
#print axioms Ghost.Best.replayed
#print axioms Ghost.Best.replacementDepth
#print axioms Ghost.Best.exactWalkCosts
#print axioms Ghost.Best.equalWork
