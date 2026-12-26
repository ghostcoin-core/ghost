import EraIndexed

namespace Ghost.EraArchive
open Ghost.ReceiptImport

-- A small constructive witness for the full theorem. These section labels
-- model two decoded entries, not raw compressed data.
def toyBlock (i : Nat) : Block := ⟨⟨i, i⟩, i-1, 1, [], {}, true⟩

def toyPage : EraCodec.Page where
  start := 1
  count := 2
  index := fun i => .ok (Int.ofNat (100*i))
  read := fun _ offset => .found (offset.toNat / 100) 1

def toyCall : EraCodec.Call := ⟨toyPage, id⟩
def toySource : Source := ⟨1, 2, true, [toyCall, toyCall, toyCall]⟩

def toyDecoder : EraCodec.Decoding Nat Nat Block Group Unit where
  header := fun s => .ok s.source
  body := fun s => .ok s.source
  block := fun i _ => toyBlock i
  receipts := fun _ => .ok []
  total := fun n => .ok (n+1)

def toyChecks : Inspect := ⟨fun _ _ => 513, fun _ => true, fun _ => true, fun _ _ => true⟩
def toyRow (i : Nat) := toRow toyChecks i (toyBlock i) [] (i+1)
def toyFile : Input := ⟨true, true, 2, [toyRow 1, toyRow 2]⟩
def toyGenesis : Cursor := ⟨(toyBlock 0).key, 1⟩

def toyAttempt : Attempt :=
  let choice : Choice := {headerHeight := 2, snap := toyGenesis.last}
  let calls : Calls := {
    limit := 0
    live := ⟨choice, none⟩
    ancient := { genesis := toyBlock 0, frozen := 0, previousSnap := 0, firstTD := 2, choice := choice }
  }
  ⟨[(toyRow 1).entry, (toyRow 2).entry], calls, [true, true], 2⟩

theorem exampleRead :
    decodeFiles toyDecoder toyChecks true [toySource] = some [toyFile] := by rfl

theorem exampleRows : sequence 0 toyGenesis [toyFile] := by
  simp [sequence, openFile, toyFile, toyRow, toyChecks, toRow, toyBlock, toyGenesis,
    checked, eligible, Decoded, clear, advance, fileCap, maxHeight]

theorem exampleWrites : Success [toyFile] [toyAttempt] := by
  refine ⟨rfl, ?_⟩
  rw [List.forall_mem_singleton]
  exact ⟨fun h => by contradiction, rfl, rfl, rfl⟩

theorem exampleReplay :
    archive (logs [toyAttempt]) = [(toyBlock 0, []), (toyBlock 1, []), (toyBlock 2, [])] ∧
    syncs (logs [toyAttempt]) = 1 ∧ storageBytes true [toySource] = 426090 ∧
    storageBytes false [toySource] = 852180 := by
  obtain ⟨_, trace, count, reuse, fresh⟩ :=
    decodedReplay toyDecoder toyChecks [toySource] [toyFile] [toyAttempt]
      exampleRead toyGenesis exampleRows exampleWrites
  exact ⟨trace, count, reuse, fresh⟩

def endPage : EraCodec.Page where
  start := EraCodec.modulus - 1
  count := 1
  index := fun _ => .ok 100
  read := fun _ _ => .found (EraCodec.modulus - 1) 1

def endFile : Indexed :=
  ⟨endPage, 512, true, id, toyBlock, fun _ => [], fun n => n+1⟩

theorem exampleReadable : readable toyDecoder toyChecks endFile := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 1 at hi
  have z : i = 0 := by omega
  subst i
  refine ⟨⟨100, rfl, rfl⟩, ?_⟩
  intro s observed
  let n := EraCodec.modulus - 1
  change EraCodec.Event.ready ⟨n,n,n,n⟩ = EraCodec.Event.ready s at observed
  cases observed
  rfl

theorem exampleFinalRead :
    decodeFile toyDecoder toyChecks true (source endFile) =
      some ⟨true,true,1,[toyRow (EraCodec.modulus-1)]⟩ :=
  decodedIndex toyDecoder toyChecks endFile exampleReadable

theorem exampleFinalIndex :
    (indexedFile toyChecks endFile).rows.map Row.index = [18446744073709551615] := by
  rw [indexList]
  rfl

#print axioms exampleRead
#print axioms exampleRows
#print axioms exampleWrites
#print axioms exampleReplay
#print axioms exampleReadable
#print axioms exampleFinalRead
#print axioms exampleFinalIndex

end Ghost.EraArchive
