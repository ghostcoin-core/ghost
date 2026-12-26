import FinalObserved

namespace Ghost.VMFinal

theorem bounds : Within layout first := by constructor <;> decide +kernel

def children := observations.flatMap (fun row => row.calls)

theorem counts : observations.length = 7 ∧ children.length = 14 ∧
    (observations.map (fun row => row.events.length)).sum = 390 ∧
    (children.map (fun child => child.events.length)).sum = 539 ∧
    (observations.map (fun row => row.parent.stores.length + row.peer.stores.length)).sum = 27 ∧
    (observations.map (fun row => row.parent.journal.length + row.peer.journal.length)).sum = 10 ∧
    (observations.map (fun row => row.logs.length)).sum = 10 ∧
    (observations.map Observed.charged).sum = 878341 ∧
    (observations.filter (fun row => !row.status)).length = 2 := by decide +kernel

theorem compiled : compare layout first messages observations := by decide +kernel

end Ghost.VMFinal

#print axioms Ghost.VMFinal.bounds
#print axioms Ghost.VMFinal.counts
#print axioms Ghost.VMFinal.compiled
