import ReadFields

namespace Ghost.ReceiptRead
open HeaderParse

-- The used prefix of the two inline entries, and the optional spill.
-- Once the spill starts, it includes both inline entries.
structure Buffer where
  pair : List Bytes
  spill : List Bytes
  deriving DecidableEq

def emptyBuffer : Buffer := ⟨[],[]⟩

def valid (b : Buffer) :=
  b.pair.length ≤ 2 ∧ (b.spill ≠ [] → b.pair.length = 2)

def contents (b : Buffer) :=
  if b.spill.isEmpty then b.pair else b.spill

def push (b : Buffer) (t : Bytes) : Buffer :=
  if room b.pair.length then ⟨b.pair ++ [t],b.spill⟩
  else if b.spill.isEmpty then ⟨b.pair,b.pair ++ [t]⟩
  else ⟨b.pair,b.spill ++ [t]⟩

theorem roomBound (b : Buffer) (h : valid b) (space : room b.pair.length = true) :
    b.pair.length < 2 ∧ b.spill = [] := by
  have lt : b.pair.length < 2 := by simpa [room,slots] using space
  exact ⟨lt, Classical.byContradiction fun ne => (Nat.ne_of_lt lt) (h.2 ne)⟩

theorem pushValid {b : Buffer} (h : valid b) (t : Bytes) :
    valid (push b t) ∧ contents (push b t) = contents b ++ [t] := by
  unfold push
  split
  · next space =>
    obtain ⟨lt,e⟩ := roomBound b h space
    simp [valid,contents,e]
    omega
  · next full =>
    have eq : b.pair.length = 2 := by
      have le := h.1
      simp [room,slots] at full
      omega
    split
    · next clear => simp [valid,contents,eq,clear]
    · next used => simp [valid,contents,eq,used]

theorem allPreserved (xs : List Bytes) {b : Buffer} (h : valid b) :
    valid (xs.foldl push b) ∧ contents (xs.foldl push b) = contents b ++ xs := by
  induction xs generalizing b with
  | nil => exact ⟨h,by simp⟩
  | cons t tail ih =>
    obtain ⟨good,index⟩ := pushValid h t
    obtain ⟨held,complete⟩ := ih good
    exact ⟨held,by simp [complete,index]⟩

theorem allTopics (xs : List Bytes) : contents (xs.foldl push emptyBuffer) = xs := by
  have good : valid emptyBuffer := by simp [valid,emptyBuffer]
  simpa [contents,emptyBuffer] using (allPreserved xs good).2

inductive Topics : Bytes → List Bytes → Prop where
  | nil : Topics [] []
  | cons {raw t rest ts} (field : Field false raw t rest) (width : t.length = 32)
      (more : Topics rest ts) : Topics raw (t :: ts)

theorem topicWidths {raw ts} (h : Topics raw ts) : ∀ t ∈ ts, t.length = 32 := by
  induction h with
  | nil => simp
  | cons _ len _ ih => simp [len]; exact ih

def scanTopics : Nat → Bytes → Buffer → Option Buffer
  | 0, raw, b => if raw.isEmpty then some b else none
  | fuel+1, raw, b =>
    if raw.isEmpty then some b else
    withField false raw fun topic rest =>
      if !topicValid topic then none else scanTopics fuel rest (push b topic)

theorem scanComplete {raw topics} (h : Topics raw topics) {fuel : Nat} (size : raw.length ≤ fuel)
    (b : Buffer) : scanTopics fuel raw b = some (topics.foldl push b) := by
  induction h generalizing b fuel with
  | nil => cases fuel <;> rfl
  | @cons xs t rest ts field w _ ih =>
    have less := advances field
    have more : xs.isEmpty = false := by
      cases xs <;> simp_all
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [scanTopics,more,if_neg (by decide),withFieldIff]
      exact ⟨t,rest,field,gateIff.mpr ⟨by simp [topicValid,w],ih (by omega) (push b t)⟩⟩

theorem scanSound {raw b out fuel} (h : scanTopics fuel raw b = some out) :
    ∃ ts, Topics raw ts ∧ ts.foldl push b = out := by
  induction fuel generalizing raw b with
  | zero =>
    cases raw with
    | nil => exact ⟨[],.nil,Option.some.inj h⟩
    | cons => contradiction
  | succ fuel ih =>
    cases raw with
    | nil => exact ⟨[],.nil,Option.some.inj h⟩
    | cons x xs =>
      rw [scanTopics,if_neg (by simp),withFieldIff] at h
      obtain ⟨t,rest,field,ok⟩ := h
      obtain ⟨w,r⟩ := gateIff.mp ok
      obtain ⟨ts,l,e⟩ := ih r
      exact ⟨t::ts,.cons field (by simpa [topicValid] using w) l,e⟩

def readTopics (raw : Bytes) :=
  (scanTopics raw.length raw emptyBuffer).map contents

theorem readTopicsIff {raw topics} : readTopics raw = some topics ↔ Topics raw topics := by
  rw [readTopics,Option.map_eq_some_iff]
  constructor
  · rintro ⟨out,scan,rfl⟩
    obtain ⟨ts,h,rfl⟩ := scanSound scan
    rwa [allTopics]
  · intro h
    exact ⟨_,scanComplete h (Nat.le_refl _) emptyBuffer,allTopics topics⟩

structure Log where
  address : Bytes
  topics : List Bytes
  data : Bytes
  deriving DecidableEq

def LogShape (bytes : Bytes) (l : Log) : Prop :=
  ∃ a topics b, Field false bytes l.address a ∧ Field true a topics b ∧
    Topics topics l.topics ∧ Field false b l.data [] ∧ l.address.length = 20

def parseLog (bytes : Bytes) : Option Log :=
  withField false bytes fun address a =>
    withField true a fun items b =>
      (readTopics items).bind fun topics =>
        lastField false b fun data =>
          if !addressValid address then none else some ⟨address,topics,data⟩

theorem logIff {raw l} : parseLog raw = some l ↔ LogShape raw l := by
  simp only [parseLog,withFieldIff,Option.bind_eq_some_iff,readTopicsIff,lastFieldIff,
    gateIff,addressValid,decide_eq_true_eq,Option.some.injEq]
  constructor
  · rintro ⟨addr,a,f,topics,b,g,ts,h,data,d,w,rfl⟩
    exact ⟨a,topics,b,f,g,h,d,w⟩
  · obtain ⟨addr,ts,data⟩ := l
    rintro ⟨a,topics,b,f,g,h,d,w⟩
    exact ⟨addr,a,f,topics,b,g,ts,h,data,d,w,rfl⟩

theorem logWidths {raw l} (h : parseLog raw = some l) :
    l.address.length = 20 ∧ (∀ t ∈ l.topics, t.length = 32) ∧ l.data.length < 2^32 := by
  obtain ⟨_,_,_,_,_,topics,data,w⟩ := logIff.mp h
  exact ⟨w,topicWidths topics,fieldLimit data⟩

#print axioms roomBound
#print axioms pushValid
#print axioms allPreserved
#print axioms allTopics
#print axioms topicWidths
#print axioms scanComplete
#print axioms scanSound
#print axioms readTopicsIff
#print axioms logIff
#print axioms logWidths

end Ghost.ReceiptRead
