import HistoryRecordCover

namespace Ghost.HistoryRecords

-- A group number is an abstract identity of a fresh backing array
-- within this call. The offset identifies one [SaltSize]byte element.
structure Cell where
  group : Nat
  offset : Nat
  deriving DecidableEq

structure Cursor where
  group : Nat
  next : Nat
  limit : Nat
  deriving DecidableEq

def initial : Cursor := ⟨0,0,0⟩
def safe (p : Cursor) := p.next ≤ p.limit ∧ p.limit ≤ 16
def rank (a : Cell) := 16*a.group + a.offset
def frontier (p : Cursor) := 16*p.group + p.next

structure Request where
  used : Nat
  reserved : Nat
  input : List UInt8

def prepare (p : Cursor) (q : Request) :=
  if p.next = p.limit then Cursor.mk (p.group+1) 0 (chunk q.used q.reserved)
  else p

def takeCell (p : Cursor) (q : Request) : Cell :=
  let chosen := prepare p q
  ⟨chosen.group,chosen.next⟩

def advance (p : Cursor) (q : Request) :=
  let chosen := prepare p q
  {chosen with next := chosen.next+1}

theorem chunkBounds (used reserved : Nat) :
    1 ≤ chunk used reserved ∧ chunk used reserved * saltSize ≤ 256 ∧
    chunk used reserved ≤ max 1 (reserved-used) := by
  unfold chunk saltSize
  omega

theorem singleSalt (q : Request) (noSpare : q.reserved ≤ q.used) :
    (advance initial q).limit = 1 := by
  simp [advance,prepare,initial,chunk,Nat.sub_eq_zero_of_le noSpare]

theorem progression (p : Cursor) (q : Request) (valid : safe p) :
    safe (advance p q) ∧ (takeCell p q).offset < (advance p q).limit ∧
    frontier p ≤ rank (takeCell p q) ∧ rank (takeCell p q) + 1 = frontier (advance p q) := by
  have limits := chunkBounds q.used q.reserved
  unfold saltSize at limits
  unfold safe at valid
  unfold safe advance takeCell prepare frontier rank
  by_cases more : p.next = p.limit
  · simp only [if_pos more,and_true]
    omega
  · simp only [if_neg more]
    omega

def saltBytes (q : Request) := q.input.drop (q.input.length-saltSize)

theorem saltWidth (x : Entry) (ps : List Part) (p : Part) (q : Request)
    (ok : route x.header = some ps) (part : p ∈ ps) (salt : p.salted = true)
    (size : q.input.length = x.header.size) :
    (saltBytes q).length = saltSize ∧
    saltBytes q = q.input.drop (p.offset+p.width) := by
  have bounds := ((shape x.header ps ok).2.2 p part).2.2.1 salt
  simp only [saltBytes,List.length_drop]
  have exactStart : q.input.length - saltSize = p.offset+p.width := by omega
  rw [exactStart]
  simp only [and_true]
  omega

abbrev Write := Cell × List UInt8

def writes : Cursor → List Request → List Write
  | _,[] => []
  | p,q::qs => (takeCell p q,saltBytes q) :: writes (advance p q) qs

theorem afterFrontier (p : Cursor) (qs : List Request) (valid : safe p) :
    ∀ a ∈ (writes p qs).map Prod.fst, frontier p ≤ rank a := by
  induction qs generalizing p with
  | nil => simp [writes]
  | cons q qs ih =>
    obtain ⟨next,_,below,strict⟩ := progression p q valid
    rw [writes,List.map_cons,List.forall_mem_cons]
    exact ⟨below,fun a mem => Nat.le_trans (by omega) (ih _ next a mem)⟩

theorem independent (p : Cursor) (qs : List Request) (valid : safe p) :
    ((writes p qs).map Prod.fst).Nodup := by
  induction qs generalizing p with
  | nil => simp [writes]
  | cons q qs ih =>
    obtain ⟨next,_,_,strict⟩ := progression p q valid
    rw [writes,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _ next⟩
    intro later
    have impossible := afterFrontier _ _ next (takeCell p q) later
    omega

theorem orderedValues (p : Cursor) (qs : List Request) :
    (writes p qs).map Prod.snd = qs.map saltBytes := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => simp [writes,ih]

-- Go creates new arrays disjoint from the wire. Every copy or later
-- independent mutation targets one cell in such an array.
inductive Location where
  | wire (source : Nat)
  | stored (cell : Cell)
  deriving DecidableEq

abbrev Memory := Location → List UInt8

def store (m : Memory) (w : Write) : Memory :=
  fun addr => if addr = .stored w.1 then w.2 else m addr

theorem unchanged (m : Memory) (ws : List Write) (a : Cell) (other : a ∉ ws.map Prod.fst) :
    (ws.foldl store m) (.stored a) = m (.stored a) := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at other
    rw [List.foldl_cons,ih _ other.2]
    simp [store,other.1]

theorem wireUnchanged (m : Memory) (ws : List Write) (i : Nat) :
    (ws.foldl store m) (.wire i) = m (.wire i) := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih]
    simp [store]

theorem saved (m : Memory) (ws : List Write) (unique : (ws.map Prod.fst).Nodup) :
    ∀ w ∈ ws, (ws.foldl store m) (.stored w.1) = w.2 := by
  induction ws generalizing m with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rw [List.forall_mem_cons,List.foldl_cons]
    exact ⟨by rw [unchanged _ _ _ unique.1]; simp [store],ih _ unique.2⟩

theorem allCopies (m : Memory) (qs : List Request) :
    let ws := writes initial qs
    (ws.map Prod.fst).Nodup ∧ ws.map Prod.snd = qs.map saltBytes ∧
    (∀ w ∈ ws, (ws.foldl store m) (.stored w.1) = w.2) ∧
    ∀ i, (ws.foldl store m) (.wire i) = m (.wire i) := by
  have unique := independent initial qs (by simp [safe,initial])
  exact ⟨unique,orderedValues _ _,saved _ _ unique,wireUnchanged _ _⟩

#print axioms chunkBounds
#print axioms singleSalt
#print axioms progression
#print axioms saltWidth
#print axioms afterFrontier
#print axioms independent
#print axioms orderedValues
#print axioms unchanged
#print axioms wireUnchanged
#print axioms saved
#print axioms allCopies

end Ghost.HistoryRecords
