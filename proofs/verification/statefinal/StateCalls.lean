import StateHistory

namespace Ghost.StateFinal

abbrev Sample := Word × Word × Word × Word

structure Call where
  args : Sample
  writes : Writes
  samples : List Sample
  reverted : Bool
  status : Nat
  after : Sample
  deriving DecidableEq, Repr

-- The overlay program stores three words at locations 1, 2, 1 and
-- returns or reverts according to its fourth input. The contract is
-- already live, with nonempty code and no self-destruction.
def callWrites (args : Sample) : Writes := [(1,args.1),(2,args.2.1),(1,args.2.2.1)]

def callTx (args : Sample) : Tx :=
  {writes := callWrites args,clearEmpty := true,reverted := args.2.2.2 != 0}

def sample (source : Backend) (a : Account) : Sample :=
  (get source a 1,getCommitted source a 1,get source a 2,getCommitted source a 2)

def running (source : Backend) (a : Account) (xs : Writes) :=
  {a with cells := (nodeBatch source a.cleared a.cells xs).1}

theorem inFlight (source read : Backend) {a : Account} (h : Well a) (live : a.live = true)
    (xs : Writes) (k : Key) :
    let t := running source a xs
    get read t k = patch (book a.cells) xs k ∧ getCommitted read t k = book a.cells k := by
  have b := batch source h.good xs
  simp only [running,get,getCommitted,live,↓reduceIte,(latestRead read (b.good k)).value,
    (committedRead read (b.good k)).value,(b.reach k).committed]
  exact ⟨congrFun b.value k,(h.settled k).symm⟩

theorem sampled (source read : Backend) {a : Account} (h : Well a) (live : a.live = true)
    (xs : Writes) :
    sample read (running source a xs) =
      (patch (book a.cells) xs 1,book a.cells 1,patch (book a.cells) xs 2,book a.cells 2) := by
  simp only [sample,(inFlight source read h live xs 1).1,(inFlight source read h live xs 1).2,
    (inFlight source read h live xs 2).1,(inFlight source read h live xs 2).2]

theorem callResult (source : Backend) {a : Account} (h : Well a) (live : a.live = true)
    (args : Sample) :
    view (nodeTx source a (callTx args)) =
      if args.2.2.2 = 0 then ⟨true,patch (book a.cells) (callWrites args)⟩ else view a := by
  rw [(transaction source h _).2]
  by_cases success : args.2.2.2 = 0 <;> simp [expected,callTx,view,live,success]

theorem finalPair (source read : Backend) {a : Account} (h : Well a) (live : a.live = true)
    (args : Sample) (k : Key) :
    let t := nodeTx source a (callTx args)
    let want := if args.2.2.2 = 0 then patch (book a.cells) (callWrites args) k else book a.cells k
    get read t k = want ∧ getCommitted read t k = want := by
  have r := readback read (transaction source h (callTx args)).1 k
  rw [callResult source h live args] at r
  by_cases accepted : args.2.2.2 = 0 <;> simpa [accepted,view] using r

def probeCalls (source : Backend) (a : Account) : List Call → Sample → Bool
  | [],last => decide (sample source (nodeCommit a) = last)
  | x :: xs,last =>
    let ws := callWrites x.args
    let tx := callTx x.args
    let after := nodeTx source a tx
    decide (x.writes = ws) &&
    decide (x.samples = [0,1,2,3].map (fun i => sample source (running source a (ws.take i)))) &&
    decide (x.reverted = tx.reverted) &&
    decide (x.status = if tx.reverted then 0 else 1) &&
    decide (x.after = sample source after) &&
    probeCalls source after xs last

def callSeed := fresh true (fun k => if k = 1 then 17 else if k = 2 then 510 else 0)

end Ghost.StateFinal

#print axioms Ghost.StateFinal.inFlight
#print axioms Ghost.StateFinal.sampled
#print axioms Ghost.StateFinal.callResult
#print axioms Ghost.StateFinal.finalPair
