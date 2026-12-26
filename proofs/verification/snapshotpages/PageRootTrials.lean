import PageRootRead
import PageRootRows

namespace Ghost.SnapshotPages

def rootObservation (t : RootTrial) :=
  let s : LeafSource := ⟨[65,66],fun _ => .absent,
    fun i => t.probes[i-t.first]?.getD .exhausted⟩
  let w := copyRoots s (List.range' t.first t.probes.length)
  let releases := w.actions.count .release
  (t.first + w.values.length, w.values, w.failure, w.actions.length - releases, releases)

theorem rootTrialCoverage :
    rootTrials.length = 9 ∧ rootTrials.map RootTrial.next =
      [4099,4096,4097,4097,4097,4097,4097,4097,4098] ∧
    rootTrials.filterMap RootTrial.failure = [1,2,2] := by
  decide +kernel

theorem rootDifferential :
    rootTrials.map rootObservation =
      rootTrials.map (fun t => (t.next,t.values,t.failure,t.advances,t.releases)) := by
  decide +kernel

#print axioms rootTrialCoverage
#print axioms rootDifferential

end Ghost.SnapshotPages
