import SettlementSupply

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder totalOf)
open Ghost.Supply (State)
open Ghost.Emission (issued)
open Ghost.Reorganization (Labels walk route)

variable {keys : List Holder} {s : State} {tip work initial current : Nat}
    {f : Frame} {fs : List Frame}

def followed (keys : List Holder) (initial work : Nat) (fs : List Frame) (f : Frame)
    (s : State) :=
  Path keys initial (fs ++ [f]) (block f).hash ((block f).difficulty + work) (value f s)

theorem selectedPath (prior : Path keys initial fs tip work s)
    (edge : Extension keys s fs.length tip work f)
    (head : (Choice.race f.step).current = some current)
    (wins : published f .canonical) :
    followed keys initial work fs f s ∧ work < (block f).difficulty + work :=
  ⟨.extend prior edge ((selected edge.observed edge.td head).mp wins).1,grows edge⟩

theorem sidePath (prior : Path keys initial fs tip work s)
    (edge : Extension keys s fs.length tip work f)
    (head : (Choice.race f.step).current = some current)
    (kept : published f .side) :
    followed keys initial work fs f s ∧ ¬published f .canonical := by
  obtain ⟨ok,lose⟩ := (side edge.observed edge.td head).mp kept
  exact ⟨.extend prior edge ok,fun yes =>
    lose ((selected edge.observed edge.td head).mp yes).2.1⟩

theorem selectedSupply (distinct : keys.Nodup)
    (prior : Path keys initial fs tip work s) (edge : Extension keys s fs.length tip work f)
    (head : (Choice.race f.step).current = some current) (wins : published f .canonical)
    {get : Lookup} (disk : preserved get f fs) :
    totalOf (reopened get f) keys + burned fs + f.candidate.gas * f.base =
      issued .fast (fs.length+1) ∧
    read f .receipts = some (receiptValue f) ∧ read f .body = some (f.bodyBytes f.rows) ∧
    read f .td = some ((block f).difficulty + work) ∧
    (∀ q, q ∉ keys → get f.candidate.stateRoot.1 q = some 0) := by
  have path := (selectedPath prior edge head wins).1
  have ok := ((selected edge.observed edge.td head).mp wins).1
  have reads := readAll edge.observed ok edge.td
  have result := readSupply distinct path disk
  refine ⟨?_,reads.2.1,reads.1,reads.2.2.2.1,result.2⟩
  simpa [burned,burn,Nat.add_assoc] using result.1

-- The parent walk can stop before the candidate is published. Use its
-- actual return to construct the reorganization observation in the writer.
def forkEvent (l : Labels) (f : Frame) (old new : List HeadPublication.Block) :=
  ∃ r, Import.published f.candidate (route l f.step (walk old new)).pub = some r ∧
    r.status = .canonical

theorem forkResult (edge : Extension keys s fs.length tip work f)
    (head : (Choice.race f.step).current = some current)
    (fork : tip ≠ f.step.pub.current) (l : Labels) (old new : List HeadPublication.Block) :
    forkEvent l f old new ↔ accepted f ∧
      Choice.wins (Choice.race f.step) current ((block f).difficulty + work) ∧
      ∃ plan, walk old new = .ok plan := by
  have ne : (block f).parent ≠ f.step.pub.current := by rwa [edge.parent]
  rw [forkEvent,Reorganization.forkIff _ _ _ edge.observed.choice edge.td head ne,acceptedIff]
  simp only [block,and_assoc]

theorem replaced (prior : Path keys initial fs tip work s)
    (edge : Extension keys s fs.length tip work f)
    (head : (Choice.race f.step).current = some current)
    (fork : tip ≠ f.step.pub.current) {l : Labels} {old new : List HeadPublication.Block}
    (wins : forkEvent l f old new) :
    followed keys initial work fs f s ∧ (∃ plan, walk old new = .ok plan) := by
  obtain ⟨ok,_,plan⟩ := (forkResult edge head fork l old new).mp wins
  exact ⟨.extend prior edge ok,plan⟩

theorem replacementSupply (distinct : keys.Nodup)
    (prior : Path keys initial fs tip work s) (edge : Extension keys s fs.length tip work f)
    (head : (Choice.race f.step).current = some current)
    (fork : tip ≠ f.step.pub.current) {l : Labels} {old new : List HeadPublication.Block}
    (wins : forkEvent l f old new) {get : Lookup} (disk : preserved get f fs) :
    totalOf (reopened get f) keys + burned (fs ++ [f]) = issued .fast (fs.length+1) :=
  (readSupply distinct (replaced prior edge head fork wins).1 disk).1

theorem equalHeight (distinct : keys.Nodup) {g : Frame} {gs : List Frame}
    {other : State} {otherTip otherWork : Nat}
    (left : Path keys initial (fs ++ [f]) tip work s)
    (right : Path keys initial (gs ++ [g]) otherTip otherWork other)
    (same : fs.length = gs.length)
    {a b : Lookup} (x : preserved a f fs) (y : preserved b g gs) :
    totalOf (reopened a f) keys ≤ totalOf (reopened b g) keys ↔
      burned (gs ++ [g]) ≤ burned (fs ++ [f]) := by
  have one := (readSupply distinct left x).1
  have two := (readSupply distinct right y).1
  rw [same] at one
  omega

#print axioms selectedPath
#print axioms sidePath
#print axioms selectedSupply
#print axioms forkResult
#print axioms replaced
#print axioms replacementSupply
#print axioms equalHeight

end Ghost.BlockSettlement
