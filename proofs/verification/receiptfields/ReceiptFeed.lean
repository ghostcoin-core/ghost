import ReceiptReaders
import PublicationEffects

namespace Ghost.ReceiptFields

open Ghost.Publication (Segment Input contents messages writeBlockAndSetHead canonical
  canonicalMessages canonicalSends reorgMessages reorganizedLogs)

-- Publication represents each event by a label. Quantify over the labeling
-- function so that each projected field can be checked independently.
structure BlockRows where
  id : Nat
  context : Context
  pairs : List Pair

def consistent (b : BlockRows) := ∀ r ∈ b.pairs.map Prod.snd, normalized r.status

def segment (label : Event → Nat) (removed : Bool) (b : BlockRows) : Segment :=
  let events := collect b.context (b.pairs.map Prod.fst)
    (some ((b.pairs.map Prod.snd).map persist)) removed
  ⟨b.id, events.map label⟩

def events (b : BlockRows) := flatten (walk b.context initial b.pairs)

def stream (label : Event → Nat) (removed : Bool) (bs : List BlockRows) :=
  (bs.reverse.flatMap events).map (fun e => label (mark removed e))

theorem segmentLogs (label : Event → Nat) (removed : Bool) (b : BlockRows) (ok : consistent b) :
    (segment label removed b).logs = (events b).map (fun e => label (mark removed e)) := by
  have hit := readBack b.context b.pairs ok
  simp only [segment, (collected hit removed).1, events]
  rw [List.map_map]
  rfl

theorem streamPayloads (f : Payload → Nat) (removed : Bool) (bs : List BlockRows) :
    stream (fun e => f e.body) removed bs =
      (bs.reverse.flatMap (fun b => bodies b.pairs)).map f := by
  simp [stream, events, mark, List.map_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro b _
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map f) (flattened b.context initial b.pairs)

theorem segmentOrder (label : Event → Nat) (removed : Bool) (bs : List BlockRows)
    (ok : ∀ b ∈ bs, consistent b) :
    (bs.map (segment label removed)).reverse.flatMap Segment.logs = stream label removed bs := by
  rw [← List.map_reverse, List.flatMap_map, stream, List.map_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro b mem
  exact segmentLogs label removed b (ok b (List.mem_reverse.mp mem))

theorem replayedLogs (label : Event → Nat) (old prior : List BlockRows)
    (validOld : ∀ b ∈ old, consistent b) (validNew : ∀ b ∈ prior, consistent b)
    (x : Input) (oldRows : x.oldChain = old.map (segment label true))
    (newRows : x.prior = prior.map (segment label false)) :
    (reorgMessages x).flatMap contents = stream label true old ++ stream label false prior := by
  rw [reorganizedLogs, oldRows, newRows, segmentOrder label true old validOld,
    segmentOrder label false prior validNew]

-- The new head is supplied separately by the caller. Only logs and
-- removed-log messages contribute to contents, excluding chain notices.
theorem publishedLogs (label : Event → Nat) (old prior : List BlockRows)
    (validOld : ∀ b ∈ old, consistent b) (validNew : ∀ b ∈ prior, consistent b)
    (x : Input) (oldRows : x.oldChain = old.map (segment label true))
    (newRows : x.prior = prior.map (segment label false)) (accepted : canonical x) :
    (messages (writeBlockAndSetHead x).actions).flatMap contents =
      (if x.parent = x.current then [] else stream label true old ++ stream label false prior)
      ++ x.logs := by
  have head : (canonicalMessages x).flatMap contents = x.logs := by
    unfold canonicalMessages
    split <;> split <;> simp_all only [List.flatMap_cons, contents, List.flatMap_nil,
      List.nil_append, List.append_nil, List.flatMap_append]
  rw [canonicalSends x accepted, List.flatMap_append, head]
  split
  · rfl
  rw [replayedLogs label old prior validOld validNew x oldRows newRows]

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.segmentLogs
#print axioms Ghost.ReceiptFields.streamPayloads
#print axioms Ghost.ReceiptFields.segmentOrder
#print axioms Ghost.ReceiptFields.replayedLogs
#print axioms Ghost.ReceiptFields.publishedLogs
