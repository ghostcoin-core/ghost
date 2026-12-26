import PageRead

namespace Ghost.SnapshotPages

structure ReadTrial where
  i : Nat
  probe : Probe
  answer : LeafWord
  reads : Nat
  releases : Nat

def readTrials : List ReadTrial := [
  ⟨0,.key 6 [65,66] 0 (.found [17]),.found [17],1,1⟩,
  ⟨1,.key 6 [65,66] 1 (.found [17]),.found [17],1,1⟩,
  ⟨257,.key 6 [65,66] 257 (.found [17]),.found [17],1,1⟩,
  ⟨65536,.key 6 [65,66] 65536 (.found [17]),.found [17],1,1⟩,
  ⟨4294967295,.key 6 [65,66] 4294967295 (.found [17]),.found [17],1,1⟩,
  ⟨1,.key 6 [65,66] 0 (.found [17]),.absent,0,1⟩,
  ⟨1,.key 6 [65,66] 2 (.found [17]),.absent,0,1⟩,
  ⟨1,.key 6 [65,67] 1 (.found [17]),.absent,0,1⟩,
  ⟨1,.key 1 [65] 0 (.found [17]),.absent,0,1⟩,
  ⟨1,.key 5 [65,66] 0 (.found [17]),.absent,0,1⟩,
  ⟨1,.key 7 [65,66] 0 (.found [17]),.absent,0,1⟩,
  ⟨1,.exhausted,.absent,0,1⟩,
  ⟨1,.key 6 [65,66] 1 (.absent),.absent,1,1⟩,
  ⟨1,.key 6 [65,66] 1 (.found []),.found [],1,1⟩,
  ⟨1,.failed 1,.failed 1,0,1⟩,
  ⟨1,.failed 1,.failed 1,0,1⟩,
  ⟨1,.key 6 [65,66] 1 (.failed 2),.failed 2,1,1⟩,
  ⟨1,.key 6 [65,66] 2 (.failed 2),.absent,0,1⟩]

end Ghost.SnapshotPages
