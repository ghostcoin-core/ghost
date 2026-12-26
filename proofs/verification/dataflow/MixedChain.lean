import MixedBlock

namespace Ghost.DataFlow

open Ghost.Opening (Holder totalOf)
open Ghost.Supply (testBalances)
open Ghost.ValueFlow (Op Chain)
open Ghost.Emission (issued)

def posts : Nat → List Block → List Op
  | _, [] => []
  | h, r :: rs =>
    ValueFlow.finish .fast (h+1) r.miner (program r r.items) ++ posts (h+1) rs

def paidIn (rs : List Block) := (rs.map fun r => income r.items).sum
def paidOut (rs : List Block) := (rs.map fun r => exits r.items).sum
def burning (rs : List Block) := (rs.map fun r => burned r r.items).sum
def forfeits (rs : List Block) := (rs.map fun r => lost r.items).sum
def charges (rs : List Block) := (rs.map fun r => fees r.items).sum
def rewards (rs : List Block) := (rs.map fun r => tips r r.items).sum

theorem postsAppend (rs ts : List Block) (h : Nat) :
    posts h (rs ++ ts) = posts h rs ++ posts (h + rs.length) ts := by
  induction rs generalizing h with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,posts,posts,ih,List.append_assoc,List.length_cons]
    rw [show h + 1 + rs.length = h + (rs.length + 1) by omega]

theorem lastBlock (rs : List Block) (r : Block) :
    posts 0 (rs ++ [r]) = posts 0 rs ++
      ValueFlow.finish .fast (rs.length+1) r.miner (program r r.items) := by
  rw [postsAppend,posts,posts,List.append_nil,Nat.zero_add]

structure Trace (xs : List Holder) (rs : List Block) (q : Ledger) : Prop where
  valid : Valid q
  length : q.coin.bases.length = rs.length + 1
  chain : Chain .fast xs testBalances rs.length (posts 0 rs) q.coin.state
  incoming : q.coin.state.pool.incoming = paidIn rs
  outgoing : q.coin.state.pool.outgoing = paidOut rs
  retired : q.coin.state.retired = burning rs + forfeits rs
  split : charges rs = rewards rs + burning rs

variable {xs : List Holder} {rs ts : List Block} {q u : Ledger} {r : Block} {p : Quote.Parent}

theorem emptyTrace (xs : List Holder) (fit : p.base < 2^128) :
    Trace xs [] (initial p) := ⟨origin fit,rfl,.origin,rfl,rfl,rfl,rfl⟩

theorem Trace.more (t : Trace xs rs q) (yes : step xs q r = some u) :
    Trace xs (rs ++ [r]) u := by
  obtain ⟨ok,_,history⟩ := nextKeeps t.valid yes
  obtain ⟨_,_,_,feesSplit,gain,loss,retired⟩ := totals t.valid yes
  refine ⟨ok,?_,?_,?_,?_,?_,?_⟩
  · simp [history,t.length]
  · obtain ⟨hdr,s,visit,rfl⟩ := formed yes
    have fee := (sequenceKeeps t.valid hdr visit).2.2.2
    have width := hdr.2.1
    rw [t.length] at width
    rw [lastBlock,List.length_append]
    simp only [finish,fee,t.length]
    exact .append t.chain width (effect t.valid hdr visit).legal hdr.1
  · rw [gain,t.incoming]
    simp [paidIn]
  · rw [loss,t.outgoing]
    simp [paidOut]
  · rw [retired,t.retired]
    simp [burning,forfeits]
    omega
  · have prior := t.split
    unfold charges rewards burning at *
    simp
    omega

theorem Trace.continueWith (t : Trace xs rs q) (yes : run xs q ts = some u) :
    Trace xs (rs ++ ts) u := by
  induction ts generalizing rs q with
  | nil => cases yes; simpa using t
  | cons r ts ih =>
    rw [run] at yes
    cases h : step xs q r with
    | none => simp [h] at yes
    | some v =>
      rw [h,Option.bind_some] at yes
      simpa using ih (t.more h) yes

theorem recorded (fit : p.base < 2^128) (yes : run xs (initial p) rs = some q) :
    Trace xs rs q := (emptyTrace xs fit).continueWith yes

theorem supplyTotal {s : Supply.State} {ops : List Op} {height hidden retired : Nat}
    (chain : Chain .fast xs testBalances height ops s) (keys : xs.Nodup)
    (slots : s.slots = []) (loss : s.retired = retired)
    (held : s.pool.incoming = s.pool.outgoing + hidden) :
    totalOf s.accounts xs + hidden + retired = issued .fast height := by
  obtain ⟨safe,stock,_⟩ := ValueFlow.fromGenesis keys chain
  have eq := (Supply.spendable safe).trans stock
  rw [slots,loss,held,Nat.add_sub_cancel_left] at eq
  exact eq

theorem Trace.stock (t : Trace xs rs q) (keys : xs.Nodup) :
    totalOf q.coin.state.accounts xs + assets q + burning rs + forfeits rs = issued .fast rs.length := by
  rw [Nat.add_assoc (totalOf q.coin.state.accounts xs + assets q)]
  exact supplyTotal t.chain keys t.valid.slots t.retired t.valid.funds

theorem Trace.backing (t : Trace xs rs q) : paidOut rs + assets q = paidIn rs := by
  rw [← t.outgoing,← t.incoming,t.valid.funds]

#print axioms postsAppend
#print axioms lastBlock
#print axioms emptyTrace
#print axioms Trace.more
#print axioms Trace.continueWith
#print axioms recorded
#print axioms supplyTotal
#print axioms Trace.stock
#print axioms Trace.backing

end Ghost.DataFlow
