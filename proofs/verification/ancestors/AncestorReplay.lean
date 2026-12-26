import AncestorWalk

namespace Ghost.Ancestors
open Ghost.Routing

def Done (b : Link) : Prop := b.stopBeforeImport = false ∧ b.importError = none

def singletonCalls (xs : List Link) : List Action :=
  xs.flatMap fun b => [.load b.block.key, .submit [b.block.key] false false]

def submitted (acts : List Action) : List Key :=
  acts.flatMap fun | .submit keys _ _ => keys | _ => []

theorem readPrefix (tip : Block) (pre : List Link) (b : Link) (rest : List Link)
    (passed : ∀ l ∈ pre, Done l) :
    replay tip (pre ++ b :: rest) =
      log (singletonCalls pre) (replay tip (b :: rest)) := by
  induction pre with
  | nil => simp [singletonCalls, log]
  | cons l pre ih =>
    obtain ⟨running, ok⟩ := passed l (by simp)
    have next := ih (fun x h => passed x (by simp [h]))
    rw [List.cons_append, replay, if_neg (by simp [running]), next]
    simp [singletonCalls, log, ok]

theorem stopBeforeCall (tip : Block) (pre : List Link) (b : Link) (rest : List Link)
    (passed : ∀ l ∈ pre, Done l) (stop : b.stopBeforeImport = true) :
    replay tip (pre ++ b :: rest) =
      ⟨singletonCalls pre, ⟨0, some interrupted⟩⟩ := by
  rw [readPrefix _ _ _ _ passed, replay, if_pos stop]
  simp [log]

theorem failedCall (tip : Block) (pre : List Link) (b : Link) (rest : List Link)
    (passed : ∀ l ∈ pre, Done l) (running : b.stopBeforeImport = false)
    (failed : b.importError.isSome = true) (supplied : rest = [] → b.block = tip) :
    replay tip (pre ++ b :: rest) =
      ⟨singletonCalls pre ++ (if rest.isEmpty then [] else [.load b.block.key]) ++
        [.submit [b.block.key] false false], ⟨b.block.parentHash, b.importError⟩⟩ := by
  rw [readPrefix _ _ _ _ passed, replay, if_neg (by simp [running])]
  cases rest with
  | nil => simp [log, failed, supplied rfl]
  | cons l rest => simp [log, failed]

-- Links are required to agree with the database lookup keys. The newest
-- block is first during lookup and last during the forward replay.
def Linked (path : List Link) : Prop :=
  ∀ pre child parent rest, path = pre ++ child :: parent :: rest →
    parent.block.key = predecessor child.block

theorem previousOnFailure (tip : Block) (pre : List Link) (previous b : Link) (rest : List Link)
    (coherent : Linked (pre ++ previous :: b :: rest).reverse)
    (passed : ∀ l ∈ pre ++ [previous], Done l) (running : b.stopBeforeImport = false)
    (failed : b.importError.isSome = true) (supplied : rest = [] → b.block = tip) :
    (replay tip (pre ++ previous :: b :: rest)).out = ⟨previous.block.key.hash, b.importError⟩ := by
  have parent := coherent rest.reverse b previous pre.reverse (by simp)
  have fail := failedCall tip _ b rest passed running failed supplied
  rw [List.append_assoc, List.singleton_append] at fail
  rw [fail, parent]
  rfl

theorem finalUsesTip (tip : Link) (pre : List Link)
    (passed : ∀ l ∈ pre ++ [tip], Done l) :
    replay tip.block (pre ++ [tip]) =
      ⟨singletonCalls pre ++ [.submit [tip.block.key] false false], ⟨tip.block.key.hash, none⟩⟩ := by
  have prior : ∀ b ∈ pre, Done b := fun b h => passed b (by simp [h])
  obtain ⟨running, ok⟩ := passed tip (by simp)
  rw [readPrefix tip.block pre tip [] prior, replay]
  simp [running, ok, replay, log]

theorem replayOrder (tip : Link) (pre : List Link)
    (passed : ∀ l ∈ tip :: pre, Done l) :
    submitted (replay tip.block (tip :: pre).reverse).actions =
      (tip :: pre).reverse.map (fun b => b.block.key) := by
  have good : ∀ l ∈ pre.reverse ++ [tip], Done l := by
    simpa [or_comm] using passed
  rw [List.reverse_cons, finalUsesTip tip pre.reverse good]
  have aux (xs : List Link) : submitted (singletonCalls xs) = xs.map (fun b => b.block.key) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold submitted singletonCalls at *
      simp [ih]
  unfold submitted at *
  simp [aux]

theorem anchoredReplay (tip : Link) (parents : List Link) (anchor : Link) (older : List Link)
    (cold : ∀ b ∈ tip :: parents, Through .blocks b) (ready : Anchor anchor)
    (passed : ∀ b ∈ tip :: parents, Done b) :
    recover tip (parents ++ anchor :: older) =
      ⟨checks .blocks (tip :: parents) ++ access anchor ++
        (singletonCalls parents.reverse ++ [.submit [tip.block.key] false false]),
        ⟨tip.block.key.hash, none⟩⟩ := by
  have walk := nearest .blocks (tip :: parents) anchor older cold ready
  rw [List.cons_append] at walk
  have good : ∀ b ∈ parents.reverse ++ [tip], Done b := by simpa [or_comm] using passed
  simp [recover, walk, finalUsesTip tip _ good, log]

theorem noReplayAtTip (tip : Link) (parents : List Link) (ready : Anchor tip) :
    recover tip parents = ⟨access tip, ⟨tip.block.key.hash, none⟩⟩ := by
  have walk := nearest .blocks [] tip parents (by simp) ready
  simp only [List.nil_append] at walk
  simp [recover, walk, replay, log, checks]

theorem missingState (tip : Link) (parents : List Link)
    (cold : ∀ b ∈ tip :: parents, Through .blocks b) :
    recover tip parents = ⟨checks .blocks (tip :: parents), ⟨0, some missing⟩⟩ := by
  simp [recover, ranOut .blocks _ cold, log]

theorem recoveryFailure (tip : Link) (parents : List Link) (err : Fault)
    (failed : (locate .blocks (tip :: parents)).out = .failed err) :
    (recover tip parents).out = ⟨0, some err⟩ := by
  simp [recover, failed, log]

end Ghost.Ancestors

#print axioms Ghost.Ancestors.readPrefix
#print axioms Ghost.Ancestors.stopBeforeCall
#print axioms Ghost.Ancestors.failedCall
#print axioms Ghost.Ancestors.previousOnFailure
#print axioms Ghost.Ancestors.finalUsesTip
#print axioms Ghost.Ancestors.replayOrder
#print axioms Ghost.Ancestors.anchoredReplay
#print axioms Ghost.Ancestors.noReplayAtTip
#print axioms Ghost.Ancestors.missingState
#print axioms Ghost.Ancestors.recoveryFailure
