import PageReadRows
import PageRanges
import PageRows
import PageReplies

namespace Ghost.SnapshotPages

-- Compiled traces cover all tail sizes, including exact page sets and
-- the distinct small-tree case.
theorem planCoverage : planRows.map Prod.fst = List.range 18 ++ [23,24,25,31,32,33] := by
  decide +kernel

theorem planDifferential : planRows.map Prod.snd = planRows.map (fun row => calls row.1) := by
  decide +kernel

theorem boundarySaving : (oldVisits 9).length = 16 ∧ (visits 9).length = 9 := by
  decide +kernel

theorem replyDifferential :
    replyRows.map Prod.snd = replyRows.map (fun row => pageOK 1 4 8 0 row.1) ∧
    replyRows.map Prod.snd = [true,false,false,false,false] := by
  decide +kernel

theorem replyBatchDifferential :
    replyRows.map Prod.snd =
      replyRows.map (fun row => (checkBatch 1 4 ⟨.single,8,1⟩ (some [row.1])).isNone) := by
  decide +kernel

def sampleNote (tag : Bytes) (salted : Bool) : Note :=
  ⟨List.replicate hashBytes 0, tag ++ List.replicate (noteBytes - tag.length) 0,
    if salted then some (List.replicate saltBytes 1) else none⟩

def noteSample (tag : Bytes) (salted : Bool) :=
  let raw := packed (sampleNote tag salted)
  (copiedTag raw, (raw[hashBytes + noteBytes]?.getD 2).toNat, raw.length)

theorem noteDifferential :
    noteRows.map (fun (tag, _, salt, _, _) => noteSample tag salt) =
      noteRows.map (fun (_, copied, _, flag, len) => (copied, flag, len)) := by
  decide +kernel

theorem pathDifferential :
    pathRows.map (fun (kind, _, _, _, _, count) =>
      let sizes := (List.range (pageCount count)).map fun p => occupied p count
      (kind != 0, sizes, witnessSize (kind != 0), (depth - pageLevels) * hashBytes, sizes.sum)) =
    pathRows.map (fun (_, flag, pages, size, tail, n) => (flag, pages, size, tail, n)) := by
  decide +kernel

theorem recordCoverage : pathRows.map (fun (kind, _, _, _, _, count) => (kind, count)) =
    [(0,32769), (1,4097), (2,4097), (3,17)] ∧ noteRows.length = 11 := by
  decide +kernel

-- Spill records are concatenated by bucket. The index of the first
-- spilled entry is the cumulative number from preceding buckets.
def spillPlan (start : Nat) : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | count :: rest =>
    (count, min count hintSlots, start) :: spillPlan (start + (count - hintSlots)) rest

def spillCount (counts : List Nat) := (counts.map (fun n => n - hintSlots)).sum

theorem spillOffset (start : Nat) (counts : List Nat) (next : Nat) :
    spillPlan start (counts ++ [next]) =
      spillPlan start counts ++ [(next, min next hintSlots, start + spillCount counts)] := by
  induction counts generalizing start with
  | nil => simp [spillPlan, spillCount]
  | cons head rest ih =>
    simp only [List.cons_append, spillPlan, ih, List.cons.injEq, true_and]
    simp [spillCount, Nat.add_assoc]

theorem spillDifferential :
    bucketRows.map (fun (_, rows, _) =>
      let counts := rows.map Prod.fst
      (counts.sum, spillPlan 0 counts, spillCount counts)) = bucketRows ∧
    bucketRows.map Prod.fst = [32769,4097] := by
  decide +kernel

-- The compiled single-step trace also records value reads and physical
-- releases. A nil borrowed value differs from a present zero-length record.
def scanObservation (t : ReadTrial) :=
  let s : LeafSource := ⟨[65,66], fun _ => .absent, fun _ => t.probe⟩
  let reads := match t.probe with
    | .key n stem pos _ => if scanKey n 2 (stem == s.stem) pos t.i then 1 else 0
    | _ => 0
  (nextWord s t.i, reads, (walk s true [t.i]).actions.count .release)

theorem scanDifferential :
    readTrials.map scanObservation =
      readTrials.map (fun t => (t.answer,t.reads,t.releases)) := by
  decide +kernel

theorem scanCoverage :
    readTrials.length = 18 ∧ (readTrials.map ReadTrial.reads).sum = 8 ∧
    (readTrials.map ReadTrial.answer).count .absent = 9 ∧
    (readTrials.map ReadTrial.answer).count (.failed 1) = 2 ∧
    (readTrials.map ReadTrial.answer).count (.failed 2) = 1 := by
  decide +kernel

#print axioms scanDifferential
#print axioms scanCoverage
#print axioms planCoverage
#print axioms planDifferential
#print axioms boundarySaving
#print axioms replyDifferential
#print axioms replyBatchDifferential
#print axioms noteDifferential
#print axioms pathDifferential
#print axioms recordCoverage
#print axioms spillOffset
#print axioms spillDifferential

end Ghost.SnapshotPages
