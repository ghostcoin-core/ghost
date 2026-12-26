import CopyRows

namespace Ghost.StateCopy

theorem numberOfHistories : observed.length = 4 := by decide

theorem numberOfFrames : (observed.map (fun p => p.frames.length)).sum = 28 := by decide

theorem observedMaps : observed.map frames = observed.map Probe.frames := by decide

theorem observedChild : observed.map reopened = observed.map Probe.child := by decide

theorem observedParent : observed.map recovered = observed.map Probe.parent := by decide

#print axioms numberOfHistories
#print axioms numberOfFrames
#print axioms observedMaps
#print axioms observedChild
#print axioms observedParent

end Ghost.StateCopy
