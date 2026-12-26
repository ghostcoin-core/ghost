import HistoryObserved

namespace Ghost.PathRecovery

theorem flagsObserved : formatOK flagged = true ∧
    recoverable flagged.h.header.parent (some 0) 1 [flagged.data] = false := by decide

theorem tablesObserved : actual.records.length = 3 ∧ actual.records.all formatOK = true := by decide

theorem framesObserved :
    actual.layers.map Frame.id = [1,2,3,4] ∧
    actual.records.map (fun x => x.h.header.block) = [25,42,61] ∧
    everyFrame actual actual.layers actual.records = true := by decide

theorem candidatesObserved :
    beforeAfter actual 4 actual.before = true ∧ beforeAfter actual 1 actual.after = true ∧
    actual.before = [(some 1,true),(some 2,true),(some 3,true),(some 4,false)] ∧
    actual.after = [(some 1,false),(none,false),(none,false),(none,false)] := by decide

theorem recoveryObserved : recoveredOK actual id = true := by decide

theorem reversedObserved : recoveredOK actual reverseOrder = true := by decide

end Ghost.PathRecovery

#print axioms Ghost.PathRecovery.flagsObserved
#print axioms Ghost.PathRecovery.tablesObserved
#print axioms Ghost.PathRecovery.framesObserved
#print axioms Ghost.PathRecovery.candidatesObserved
#print axioms Ghost.PathRecovery.recoveryObserved
#print axioms Ghost.PathRecovery.reversedObserved
