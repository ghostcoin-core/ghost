import PageRootCopy

namespace Ghost.SnapshotPages

structure RootTrial where
  first : Nat
  probes : List Probe
  next : Nat
  values : List Bytes
  failure : Option Nat
  advances : Nat
  releases : Nat

def rootTrials : List RootTrial := [
  ⟨4096,[.key 6 [65,66] 4096 (.found (List.replicate 32 1)),.key 6 [65,66] 4097 (.found (List.replicate 32 2)),.key 6 [65,66] 4098 (.found (List.replicate 32 3))],4099,[List.replicate 32 1,List.replicate 32 2,List.replicate 32 3],none,3,1⟩,
  ⟨4096,[.key 6 [65,66] 4097 (.found (List.replicate 32 1)),.key 6 [65,66] 4097 (.found (List.replicate 32 2)),.key 6 [65,66] 4098 (.found (List.replicate 32 3))],4096,[],none,1,1⟩,
  ⟨4096,[.key 6 [65,66] 4096 (.found (List.replicate 32 1)),.key 6 [65,66] 4098 (.found (List.replicate 32 2)),.key 6 [65,66] 4098 (.found (List.replicate 32 3))],4097,[List.replicate 32 1],none,2,1⟩,
  ⟨4096,[.key 6 [65,66] 4096 (.found (List.replicate 32 1)),.key 6 [65,66] 4097 (.found (List.replicate 31 2)),.key 6 [65,66] 4098 (.found (List.replicate 32 3))],4097,[List.replicate 32 1],none,2,1⟩,
  ⟨4096,[.key 6 [65,66] 4096 (.found (List.replicate 32 1)),.key 6 [65,66] 4097 (.found (List.replicate 33 2)),.key 6 [65,66] 4098 (.found (List.replicate 32 3))],4097,[List.replicate 32 1],none,2,1⟩,
  ⟨4096,[.key 6 [65,66] 4096 (.found (List.replicate 32 1)),.key 6 [65,66] 4097 (.absent),.key 6 [65,66] 4098 (.found (List.replicate 32 3))],4097,[List.replicate 32 1],none,2,1⟩,
  ⟨4096,[.key 6 [65,66] 4096 (.found (List.replicate 32 1)),.failed 1,.key 6 [65,66] 4098 (.found (List.replicate 32 3))],4097,[List.replicate 32 1],some 1,2,1⟩,
  ⟨4096,[.key 6 [65,66] 4096 (.found (List.replicate 32 1)),.key 6 [65,66] 4097 (.failed 2),.key 6 [65,66] 4098 (.found (List.replicate 32 3))],4097,[List.replicate 32 1],some 2,2,1⟩,
  ⟨4096,[.key 6 [65,66] 4096 (.found (List.replicate 32 1)),.key 6 [65,66] 4097 (.found (List.replicate 32 2)),.key 6 [65,66] 4098 (.failed 2)],4098,[List.replicate 32 1,List.replicate 32 2],some 2,3,1⟩]

end Ghost.SnapshotPages
