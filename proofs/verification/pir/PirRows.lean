-- Recorded from live core/ghostpir execution via Go test overlay.
namespace Ghost.PIRProtocol

structure ObservedShape where
  recordSize : Nat
  records : Nat
  recordsPerCell : Nat
  cellsPerRecord : Nat
  rows : Nat
  cols : Nat
  queryBytes : Nat
  answerBytes : Nat

def observedShapes : List ObservedShape := [
  ⟨380, 1, 10, 1, 1, 1, 12840, 14376⟩,
  ⟨380, 300, 10, 1, 6, 5, 64040, 86056⟩,
  ⟨4096, 7, 1, 1, 3, 3, 38440, 43048⟩,
  ⟨5000, 30, 1, 2, 8, 8, 102440, 114728⟩,
  ⟨429, 1000, 9, 1, 11, 11, 140840, 157736⟩,
  ⟨128, 64, 32, 1, 2, 1, 12840, 28712⟩,
  ⟨4096, 268435456, 1, 1, 16384, 16384, 209715240, 234881064⟩]

structure ObservedRefusal where
  expectedCols : Nat
  wireLen : Nat
  magicOk : Bool
  seedOk : Bool
  headerCount : Nat
  coeffTooBig : Bool
  errCode : Nat
  answered : Bool

def observedRefusals : List ObservedRefusal := [
  ⟨5, 64039, true, true, 5, false, 1, false⟩,
  ⟨5, 64041, true, true, 5, false, 1, false⟩,
  ⟨5, 64040, false, true, 5, false, 1, false⟩,
  ⟨5, 64040, true, false, 5, false, 2, false⟩,
  ⟨5, 64040, true, true, 6, false, 1, false⟩,
  ⟨5, 64040, true, true, 5, true, 3, false⟩]

structure ObservedPair where
  recordSize : Nat
  records : Nat
  rows : Nat
  cols : Nat
  idxA : Nat
  idxB : Nat
  colA : Nat
  rowA : Nat
  colB : Nat
  rowB : Nat
  queryBytesA : Nat
  queryBytesB : Nat
  answerBytesA : Nat
  answerBytesB : Nat
  queryHeaderEq : Bool
  answerHeaderEq : Bool
  logEq : Bool
  decodedEq : Bool

def observedPairs : List ObservedPair := [
  ⟨380, 300, 6, 5, 0, 299, 0, 0, 4, 5, 64040, 64040, 86056, 86056, true, true, true, true⟩,
  ⟨380, 300, 6, 5, 17, 211, 0, 1, 3, 3, 64040, 64040, 86056, 86056, true, true, true, true⟩,
  ⟨5000, 30, 8, 8, 0, 29, 0, 0, 7, 2, 102440, 102440, 114728, 114728, true, true, true, true⟩,
  ⟨5000, 30, 8, 8, 3, 22, 0, 6, 5, 4, 102440, 102440, 114728, 114728, true, true, true, true⟩]

structure ObservedLifecycle where
  head : Nat
  anchor : Nat
  rebuilt : Bool
  rebuilds : Nat
  retainedCount : Nat
  oldEvicted : Bool

def observedLifecycle : List ObservedLifecycle := [
  ⟨19, 0, true, 1, 1, false⟩,
  ⟨20, 20, true, 2, 1, true⟩,
  ⟨25, 20, false, 2, 1, false⟩,
  ⟨27, 20, true, 3, 1, true⟩]

structure ObservedRestart where
  head : Nat
  expectedAnchor : Nat
  served : Bool
  servedAnchor : Nat
  tailBlocks : Nat
  stateReadsDelta : Nat

def observedRestart : List ObservedRestart := [
  ⟨47, 40, false, 0, 0, 1⟩,
  ⟨59, 40, false, 0, 0, 0⟩,
  ⟨60, 60, true, 60, 0, 1⟩,
  ⟨61, 60, true, 60, 1, 1⟩]

structure ObservedBulk where
  anchor : Nat
  head : Nat
  after : Nat
  returned : Nat
  firstBlock : Nat
  lastBlock : Nat

def observedBulk : List ObservedBulk := [
  ⟨20, 23, 0, 3, 21, 23⟩,
  ⟨20, 23, 19, 3, 21, 23⟩,
  ⟨20, 23, 20, 3, 21, 23⟩,
  ⟨20, 23, 21, 2, 22, 23⟩,
  ⟨20, 23, 22, 1, 23, 23⟩,
  ⟨20, 23, 23, 0, 0, 0⟩,
  ⟨20, 23, 100, 0, 0, 0⟩]

structure ObservedHint where
  leafCount : Nat
  bucketCount : Nat
  bucketTotal : Nat
  inlineSlots : Nat
  overflowOffset : Nat
  overflowCount : Nat
  totalOverflow : Nat

def observedHint : ObservedHint := ⟨59, 1, 59, 16, 0, 43, 43⟩

end Ghost.PIRProtocol
