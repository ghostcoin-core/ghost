import PrivateAcceptance

namespace Ghost.PrivateSettlement

open Ghost.Opening (Holder)
open Ghost.Supply (State testBalances)
open Ghost.ValueFlow (Op Chain finish)
open Ghost.NoteStock (Book Change)

def programAt : Nat → List Row → List Op
  | _, [] => []
  | h, r :: rs =>
    finish .fast (h+1) r.miner (writes r.miner r.base r.job) ++ programAt (h+1) rs

def events (rs : List Row) := rs.map fun r => delta r.job

def burns (rs : List Row) := (rs.map fun r => loss r.base r.job).sum

theorem programAppend (rs ts : List Row) (h : Nat) :
    programAt h (rs ++ ts) = programAt h rs ++ programAt (h + rs.length) ts := by
  induction rs generalizing h with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,programAt,programAt,ih,List.append_assoc,List.length_cons]
    rw [show h + 1 + rs.length = h + (rs.length + 1) by omega]

theorem oneMore (rs : List Row) (r : Row) :
    programAt 0 (rs ++ [r]) = programAt 0 rs ++
      finish .fast (rs.length+1) r.miner (writes r.miner r.base r.job) := by
  rw [programAppend,programAt,programAt,List.append_nil,Nat.zero_add]

structure Trace (xs : List Holder) (rs : List Row) (q : Snapshot) : Prop where
  length : q.bases.length = rs.length + 1
  chain : Chain .fast xs testBalances rs.length (programAt 0 rs) q.state
  notes : NoteStock.changes NoteStock.empty (events rs) = some q.book
  incoming : q.state.pool.incoming = ((events rs).map Change.gain).sum
  outgoing : q.state.pool.outgoing = ((events rs).map Change.cost).sum
  retired : q.state.retired = burns rs
  slots : q.state.slots = []

variable {xs : List Holder} {rs ts : List Row} {q u v : Snapshot} {r : Row}

theorem emptyTrace (xs : List Holder) (parent : Quote.Parent) :
    Trace xs [] (initial parent) :=
  ⟨rfl,.origin,rfl,rfl,rfl,rfl,rfl⟩

theorem Trace.sound (path : Trace xs rs q) : NoteStock.Sound q.book :=
  NoteStock.valid NoteStock.origin path.notes

theorem Trace.funds (path : Trace xs rs q) :
    q.state.pool.incoming = q.state.pool.outgoing + NoteStock.balance q.book.live := by
  rw [path.incoming,path.outgoing,NoteStock.exactBalance path.notes,Nat.add_comm]

theorem movements (m : Holder) (base : Nat) (s : State) (j : Job) :
    (applyJob m base s j).pool.incoming = s.pool.incoming + (delta j).gain ∧
    (applyJob m base s j).pool.outgoing = s.pool.outgoing + (delta j).cost ∧
    (applyJob m base s j).retired = s.retired + loss base j ∧
    (applyJob m base s j).slots = s.slots := by
  cases j with
  | quiet => exact ⟨rfl,rfl,rfl,rfl⟩
  | commit => exact ⟨rfl,rfl,rfl,rfl⟩
  | reveal w => exact ⟨rfl,Nat.add_assoc _ _ _,rfl,rfl⟩

theorem Trace.append (path : Trace xs rs q) (yes : step xs q r = some u) :
    Trace xs (rs ++ [r]) u := by
  obtain ⟨⟨inside,width,_⟩,picked,eq⟩ := admitted yes
  have block := recognized yes path.sound (Nat.le_of_eq path.funds.symm)
  have len := path.length
  rw [len] at width
  obtain ⟨gain,cost,burn,slots⟩ := movements r.miner r.base q.state r.job
  have notes : NoteStock.changes NoteStock.empty (events (rs ++ [r])) = some u.book := by
    rw [show events (rs ++ [r]) = events rs ++ [delta r.job] from List.map_append,
      NoteStock.compose,path.notes]
    simp only [Option.bind_some,NoteStock.changes,picked]
  rw [eq]
  constructor
  · simp [post,len]
  · rw [oneMore,List.length_append]
    simp only [post,len]
    exact .append path.chain width block inside
  · exact notes
  · simp only [post,Supply.payMiner,gain,path.incoming]
    simp [events]
  · simp only [post,Supply.payMiner,cost,path.outgoing]
    simp [events]
  · simp only [post,Supply.payMiner,burn,path.retired]
    simp [burns]
  · exact slots.trans path.slots

theorem extend (path : Trace xs rs q) (run : execute xs q ts = some u) :
    Trace xs (rs ++ ts) u := by
  induction ts generalizing rs q with
  | nil => cases run; simpa using path
  | cons r ts ih =>
    rw [execute] at run
    cases h : step xs q r with
    | none => simp [h] at run
    | some t =>
      rw [h] at run
      simpa using ih (path.append h) run

theorem executed {parent : Quote.Parent} (run : execute xs (initial parent) rs = some q) :
    Trace xs rs q :=
  extend (emptyTrace xs parent) run

#print axioms programAppend
#print axioms oneMore
#print axioms emptyTrace
#print axioms Trace.sound
#print axioms Trace.funds
#print axioms movements
#print axioms Trace.append
#print axioms extend
#print axioms executed

end Ghost.PrivateSettlement
