import ReorgContinuity
import PublicationEffects
import ChoiceStore

namespace Ghost.Reorganization
open HeadPublication

-- Error identifiers and receipt logs are observations. The old and new
-- segments and the ordinary return from reorg come from the parent walk.
structure Labels where
  block : Block → Nat
  logs : Block → List Nat
  error : Failure → Nat

def segment (l : Labels) (b : Block) : Publication.Segment := ⟨l.block b, l.logs b⟩

def route (l : Labels) (x : Choice.Step) (r : Search) : Choice.Step :=
  match r with
  | .stop e =>
    { x with pub := { x.pub with reorgError := some (l.error e), oldChain := [], prior := [] } }
  | .ok p =>
    { x with pub := { x.pub with reorgError := none, oldChain := p.dropped.map (segment l), prior := p.added.tail.map (segment l) } }

theorem stillLinked (l : Labels) (x : Choice.Step) (r : Search) (h : Choice.Observed x) :
    Choice.Observed (route l x r) := by
  cases r <;> exact ⟨⟨h.hash, h.parent, h.returned, h.compared⟩,h.unique,h.reads⟩

theorem forkIff (l : Labels) (c : Import.Candidate) (x : Choice.Step) (h : Choice.Observed x)
    {p current : Nat} (parent : x.store.parentTD = some p)
    (total : (Choice.race x).current = some current)
    (fork : x.store.block.parent ≠ x.pub.current) (xs ys : List Block) :
    (∃ result, Import.published c (route l x (walk xs ys)).pub = some result ∧
      result.status = .canonical) ↔
    Import.accepted c ∧ c.setHead = true ∧ Choice.stored x ∧
      Choice.wins (Choice.race x) current (x.store.block.difficulty + p) ∧
      ∃ plan, walk xs ys = .ok plan := by
  cases r : walk xs ys with
  | stop e =>
    rw [Choice.importHead c _ (stillLinked l x (.stop e) h) parent total]
    simp [Choice.switched, route, fork]
  | ok plan =>
    rw [Choice.importHead c _ (stillLinked l x (.ok plan) h) parent total]
    simp [Choice.switched, route, Choice.stored, Choice.race]

theorem forkStops (l : Labels) (x : Choice.Step) (h : Choice.Observed x)
    {p current : Nat} (parent : x.store.parentTD = some p)
    (total : (Choice.race x).current = some current) (ok : Choice.stored x)
    (win : Choice.wins (Choice.race x) current (x.store.block.difficulty + p))
    (fork : x.store.block.parent ≠ x.pub.current) (xs ys : List Block)
    (e : Failure) (failed : walk xs ys = .stop e) :
    Publication.writeBlockAndSetHead (route l x (walk xs ys)).pub =
      ⟨.non, some (.reorg (l.error e)), Publication.started x.pub ++
        [.reorg x.pub.current x.pub.block]⟩ := by
  rw [failed]
  exact Choice.switchStops _ (stillLinked l x (.stop e) h) parent total ok win fork rfl

theorem headCalls (l : Labels) (x : Choice.Step) (p : Plan) (tip : Block) (rest : List Block)
    (selected : Publication.ready x.pub ∧ x.pub.selected = true)
    (fork : x.pub.parent ≠ x.pub.current) (same : x.pub.block = l.block tip)
    (order : p.added = tip :: rest) :
    Publication.writes (Publication.writeBlockAndSetHead (route l x (.ok p)).pub).actions =
      p.added.reverse.map l.block := by
  have ok : Publication.canonical (route l x (.ok p)).pub :=
    ⟨selected.1,selected.2,Or.inr rfl⟩
  rw [Publication.canonicalWrites _ ok]
  simp [route, fork, same, order, segment, Function.comp_def]

theorem logCalls (l : Labels) (x : Choice.Step) (p : Plan) :
    (Publication.reorgMessages (route l x (.ok p)).pub).flatMap Publication.contents =
    p.dropped.reverse.flatMap l.logs ++ (intermediate p).flatMap l.logs := by
  rw [Publication.reorganizedLogs]
  simp only [route, intermediate, ← List.map_reverse, List.flatMap_map, segment]

theorem displaced (l : Labels) (x : Choice.Step) (p : Plan) :
    (Publication.reorgMessages (route l x (.ok p)).pub).filterMap Publication.displaced =
      p.dropped.reverse.map l.block := by
  rw [Publication.displacedOrder]
  simp [route, Function.comp_def, segment]

end Ghost.Reorganization

#print axioms Ghost.Reorganization.stillLinked
#print axioms Ghost.Reorganization.forkIff
#print axioms Ghost.Reorganization.forkStops
#print axioms Ghost.Reorganization.headCalls
#print axioms Ghost.Reorganization.logCalls
#print axioms Ghost.Reorganization.displaced
