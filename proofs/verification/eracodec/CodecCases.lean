import CodecRows

namespace Ghost.EraCodec

-- Stage zero is the index read. Stages one through four request the
-- sections, in order. The final case has no injected file error.
def fixture (sample : Sample) (stage : Nat) : Page where
  start := initialNumber
  count := 2
  index := fun _ => if stage = 0 then .error (.other 1) else .ok sample.first
  read := fun tag _ =>
    if stage+2 = tag then .failed (.other 1)
    else .found tag (sample.sizes[tag-3]?.getD 0)

def accesses (p : Page) (s : Sample) (n : Nat) : List Int :=
  if exhausted p.start p.count n then []
  else s.index :: (match p.index n with
    | .error _ => []
    | .ok off => (scan p.read off fields).trace.map Prod.snd)

def predict (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) :
    List (Sample × Nat) → List Mark
  | [] => []
  | (sample,stage)::rest =>
    let p := fixture sample stage
    let st := step typed old n (arrive p n)
    let kept := if st.value.isSome then 3 - created typed old else 0
    let row : Mark := ⟨st.more, st.next, number st.next, (reported st.error).isSome,
                        st.value.isSome, kept, accesses p sample n⟩
    row :: predict typed st.value st.next rest

def scenario (stage : Nat) : List (Sample × Nat) :=
  [(firstSample,5)] ++
  (if stage < 5 then [(secondSample,stage)] else []) ++
  [(secondSample,5),(secondSample,5)]

def matchesTrial (t : Trial) :=
  decide (predict t.typed none initialNumber (scenario t.failAt) = t.marks)

theorem exercised : trials.map Trial.failAt = List.range 6 ++ List.range 6 ∧
    trials.map Trial.typed = List.replicate 6 false ++ List.replicate 6 true ∧
    (trials.map (fun t => t.marks.length)).sum = 46 := by decide

set_option maxHeartbeats 1200000 in
theorem compiledReads : trials.all matchesTrial = true := by decide

-- Include two consecutive end calls. Neither should attempt an index
-- read, even when the post-success position is zero.
def probes (e : Edge) (n : Nat) : Nat → List Probe
  | 0 => []
  | k+1 =>
    let active := contains e.start e.count n
    let j := if active then advance n else n
    let block := if active then some n else none
    let slot := if active then some (indexWord e.bytes e.start e.count n) else none
    ⟨block,active,active,j,number j,slot⟩ :: probes e j k

def matchesEdge (e : Edge) :=
  admitted e.bytes e.start e.count &&
  decide (e.metadataReads = [e.bytes-8,startWord e.bytes e.count]) &&
  decide (e.steps = probes e e.start (e.count+2))

theorem compiledIntervals :
    edges.map (fun e => (e.start,e.count)) =
      [(0,1),(21,2),(modulus-2,1),(modulus-3,3),(modulus-1,1)] ∧
    (edges.map (fun e => e.steps.length)).sum = 18 ∧ edges.all matchesEdge = true := by decide

theorem compiledCloses :
    owners.map (fun (owned,ok,_) => (owned,ok)) =
      [(false,false),(false,true),(true,false),(true,true)] ∧
    owners.all (fun (owned,ok,n) => decide (n = if closeOn owned ok then 1 else 0)) = true := by
  decide

#print axioms exercised
#print axioms compiledReads
#print axioms compiledIntervals
#print axioms compiledCloses

end Ghost.EraCodec
