-- Extracted from the pinned node Go AST by project.go.
-- Structural checks: Snapshotter/BulkServer single atomic slot,
-- decodeQuery header-before-unpack, AnswerContext/QueryContext decode-before-work.
namespace Ghost.PIRProtocol

def logN : Nat := 11
def ringN : Nat := 2048
def modulusQ : Nat := 1125899906826241
def qBits : Nat := 50
def pBits : Nat := 16
def delta : Nat := 17179869183
def answerBits : Nat := 28
def answerMask : Nat := 268435455
def cellBytes : Nat := 4096
def maxCols : Nat := 16384
def maxRows : Nat := 16384
def errorEta : Nat := 21

def headerBytes : Nat := 40
def queryMagic : List Nat := [71, 80, 81, 49]
def answerMagic : List Nat := [71, 80, 65, 49]

def snapshotInterval : Nat := 20
def tableCount : Nat := 8
def snapshotEntryBytes : Nat := 86
def snapshotterSlots : Nat := 1
def bulkServerSlots : Nat := 1

def topLevel : Nat := 20
def tagEntryBytes : Nat := 16
def markerEntryBytes : Nat := 49
def hintSlots : Nat := 16
def hintEntryBytes : Nat := 7
def hintBucketHeaderBytes : Nat := 16
def hintBucketRecordSize : Nat := 128
def hintOverflowRecordSize : Nat := 7
def indexBucketRecordSize : Nat := 10
def maxIndexBucketBits : Nat := 24
def noteRecordSize : Nat := 429

def defaultPerClient : Nat := 256
def defaultTotal : Nat := 4096
def fixedMiB : Nat := 64
def maxMiB : Nat := 1048576
def recordKiB : Nat := 96

def releaseDepth : Nat := 32
def tagBytes : Nat := 3
def noteBytes : Nat := 380
def saltBytes : Nat := 16
def pageLeaves : Nat := 4096
def pageLevels : Nat := 12
def pageSetPages : Nat := 8
def tailPages : Nat := 65536

end Ghost.PIRProtocol
