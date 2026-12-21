import PhysicalKeys

namespace Ghost.RootBatch
open Ghost.Opening

def command (fork : Nat) (prior : Option Nat) (drop : Bool) (added : Option Nat) :
    Option (Option Nat) :=
  match added with
  | none => if drop then some none else none
  | some n =>
    if !drop && prior.any (fun h => decide (h ≤ fork)) then none else some (some n)

theorem commandEffect {fork prior drop added final}
    (ok : Root.patch fork prior drop added = some final) :
    (command fork prior drop added).getD prior = final := by
  cases added with
  | none =>
    cases drop <;> exact Option.some.inj ok
  | some n =>
    cases drop with
    | true => exact Option.some.inj ok
    | false =>
      cases prior with
      | none => exact Option.some.inj ok
      | some h =>
        by_cases early : h ≤ fork
        · simpa [Root.patch,command,early] using ok
        · simp [Root.patch,early] at ok

structure Fork where
  stem : List Block
  old : List Block
  fresh : List Block

def Fork.before (f : Fork) := f.stem ++ f.old
def Fork.after (f : Fork) := f.stem ++ f.fresh

def plan (f : Fork) (m : Positions) (q : Query) :=
  command (f.stem.length-1) (m q) (Root.removed (m q) f.stem.length (q.path f.old))
    (Root.collect f.stem.length (q.path f.fresh))

def Planned (f : Fork) (m : Positions) (edits : List Edit) :=
  ∀ q, lastFor q edits = plan f m q

theorem disconnect (f : Fork) (q : Query) :
    Root.readyDrop (rebuild f.before q) f.stem.length (q.path f.old) := by
  have ready := (Root.moveIsRebuild (q.path f.stem) (q.path f.old) (q.path f.fresh)).1
  simpa only [Query.path,Fork.before,rebuild,List.map_append,List.length_map] using ready

theorem cellCorrect (f : Fork) (q : Query) :
    (plan f (rebuild f.before) q).getD (rebuild f.before q) = rebuild f.after q := by
  apply commandEffect
  have valid := (Root.moveIsRebuild (q.path f.stem) (q.path f.old) (q.path f.fresh)).2
  simpa only [Root.move,Query.path,Fork.before,Fork.after,rebuild,List.map_append,
    List.length_map] using valid

theorem plannedResult {f edits} (planOK : Planned f (rebuild f.before) edits) :
    run (rebuild f.before) edits = rebuild f.after := by
  funext q
  rw [endValue,planOK,cellCorrect]

def Clears (m : Positions) (edits : List Edit) :=
  ∀ q, lastFor q edits = if (m q).isSome then some none else none

def Replaces (bs : List Block) (edits : List Edit) :=
  ∀ q, lastFor q edits = (Root.collect 0 (q.path bs)).map some

theorem eraseAll {m edits} (clear : Clears m edits) : run m edits = fun _ => none := by
  funext q
  rw [endValue,clear]
  cases m q <;> rfl

theorem fillAll {bs edits} (fill : Replaces bs edits) :
    run (fun _ => none) edits = rebuild bs := by
  funext q
  rw [endValue,fill,Root.lowest,rebuild]
  cases Root.first 0 (q.path bs) <;> rfl

theorem rebuiltResult {bs m pre post} (clear : Clears m pre) (fill : Replaces bs post) :
    run m (pre ++ post) = rebuild bs := by
  rw [runAppend,eraseAll clear,fillAll fill]

end Ghost.RootBatch

#print axioms Ghost.RootBatch.commandEffect
#print axioms Ghost.RootBatch.disconnect
#print axioms Ghost.RootBatch.cellCorrect
#print axioms Ghost.RootBatch.plannedResult
#print axioms Ghost.RootBatch.eraseAll
#print axioms Ghost.RootBatch.fillAll
#print axioms Ghost.RootBatch.rebuiltResult
