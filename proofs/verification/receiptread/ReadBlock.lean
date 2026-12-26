import ReadRecords

namespace Ghost.ReceiptRead
open HeaderParse

def coinVisit (tags : Tags) (v : Visit) : Option Record :=
  if paid v.success then coinRecord tags v.log else none

def permitsCoin (k : Tags) (v : Visit) := (coinVisit k v).isSome

inductive Emits (k : Tags) : List Visit → List Record → Prop where
  | nil : Emits k [] []
  | cons {v r rest out mode} (success : v.success = true)
      (recognized : Recognized k v.log.topics v.log.data.length mode)
      (read : decode mode v.log.topics v.log.data = r)
      (tail : Emits k rest out) : Emits k (v::rest) (r::out)

theorem emissions {k vs records} :
    Emits k vs records ↔ Permits (permitsCoin k) vs ∧ vs.filterMap (coinVisit k) = records := by
  constructor
  · intro h
    induction h with
    | nil => simp [Permits]
    | @cons v r rest out mode s u e _ ih =>
      have record : coinVisit k v = some r := by
        rw [coinVisit,paid,s,if_pos rfl]
        exact coinIff.mpr ⟨mode,u,e⟩
      refine ⟨?_,by rw [List.filterMap_cons,record]; simp [ih.2]⟩
      intro x atHead
      rcases List.mem_cons.mp atHead with rfl | later
      · simp [permitsCoin,record]
      · exact ih.1 _ later
  · rintro ⟨allow,rfl⟩
    induction vs with
    | nil => exact .nil
    | cons v vs ih =>
      have current := allow v (by simp)
      have tail := ih (fun x mem => allow x (List.mem_cons_of_mem v mem))
      unfold permitsCoin at current
      cases a : coinVisit k v with
      | none => simp [a] at current
      | some r =>
        rw [List.filterMap_cons,a]
        unfold coinVisit paid at a
        split at a
        · obtain ⟨mode,s,h⟩ := coinIff.mp a
          exact .cons (by assumption) s h tail
        · contradiction

theorem emitsLength {k events records} (e : Emits k events records) :
    records.length = events.length := by
  induction e <;> simp_all

def one (account : Bytes) (tags : Tags) (raw : Bytes) : Option (List Record) :=
  let t := readReceipt account (permitsCoin tags) raw
  if t.stop = .done then some (t.calls.filterMap (coinVisit tags)) else none

def Matches (account : Bytes) (k : Tags) (raw : Bytes) (out : List Record) :=
  ∃ h logs, WellFormed raw h ∧ Prefix h.logs logs [] ∧ Emits k (events account h.success 0 logs) out

theorem oneIff {account tags raw records} :
    one account tags raw = some records ↔ Matches account tags raw records := by
  constructor
  · intro ok
    unfold one at ok
    cases e : readReceipt account (permitsCoin tags) raw with
    | mk stop n visits =>
      rw [e] at ok
      cases stop with
      | malformed | refused => contradiction
      | done =>
        obtain ⟨h,logs,u,l,_,rfl,m⟩ := receiptIff.mp e
        exact ⟨h,logs,u,l,emissions.mpr ⟨m,Option.some.inj ok⟩⟩
  · rintro ⟨h,logs,u,l,r⟩
    obtain ⟨allow,e⟩ := emissions.mp r
    have done : readReceipt account (permitsCoin tags) raw =
        ⟨.done,logs.length,events account h.success 0 logs⟩ :=
      receiptIff.mpr ⟨h,logs,u,l,rfl,rfl,allow⟩
    simp [one,done,e]

theorem failedNoRecords {k a logs out} (e : Emits k (events a false 0 logs) out) :
    out = [] ∧ ∀ l ∈ logs, l.address ≠ a := by
  have allow := (emissions.mp e).1
  have empty : events a false 0 logs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v mem
    have permitted := allow _ mem
    obtain ⟨i,l,_,_,rfl⟩ := eventIndex.mp mem
    simp [permitsCoin,coinVisit,paid] at permitted
  constructor
  · exact List.length_eq_zero_iff.mp (by rw [emitsLength e,empty]; rfl)
  · intro l m addr
    obtain ⟨i,p⟩ := List.mem_iff_getElem?.mp m
    have found : (⟨i,false,l⟩ : Visit) ∈ events a false 0 logs :=
      eventIndex.mpr ⟨i,l,p,addr,by simp⟩
    simp [empty] at found

-- A direct round trip for a one-log payment using the actual byte
-- widths. A nonmatching account cannot contribute this event.
theorem singleDeposit {a k raw h l} (envelope : WellFormed raw h)
    (success : h.success = true) (step : Step h.logs l [])
    (account : l.address = a) (topics : l.topics = [k.commit])
    {pos : HeadBytes} (good : pos.ok) {amount note salt : Bytes}
    (value : amount.length = 32) (width : note.length = 380) (size : salt.length = 16)
    (bytes : l.data = pos.wire ++ amount ++ note ++ salt) :
    one a k raw = some [.commit (pos.appended note (some salt)) amount] := by
  have read : coinRecord k l = some (.commit (pos.appended note (some salt)) amount) := by
    have shape : l = ⟨a,[k.commit],pos.wire ++ amount ++ note ++ salt⟩ := by
      cases l; simp_all
    rw [shape]
    exact commitRead good k a value width size
  obtain ⟨mode,recognized,decoded⟩ := coinIff.mp read
  apply oneIff.mpr
  refine ⟨h,[l],envelope,.cons step (.empty []),?_⟩
  simp only [events,account,if_true]
  exact .cons success recognized decoded .nil

def batch (a : Bytes) (k : Tags) : List Bytes → Option (List Record)
  | [] => some []
  | raw :: rest => (one a k raw).bind fun head => (batch a k rest).map (head ++ ·)

inductive FromBlock (a : Bytes) (k : Tags) : List Bytes → List Record → Prop where
  | nil : FromBlock a k [] []
  | cons {raw rest xs ys} (first : Matches a k raw xs) (more : FromBlock a k rest ys) :
      FromBlock a k (raw::rest) (xs++ys)

theorem batchIff {a k bytes records} : batch a k bytes = some records ↔ FromBlock a k bytes records := by
  constructor
  · induction bytes generalizing records with
    | nil =>
      intro e
      have := Option.some.inj e
      subst records
      exact .nil
    | cons raw rest ih =>
      rw [batch,Option.bind_eq_some_iff]
      rintro ⟨xs,x,y⟩
      obtain ⟨ys,b,rfl⟩ := Option.map_eq_some_iff.mp y
      exact .cons (oneIff.mp x) (ih b)
  · intro h
    induction h with
    | nil => rfl
    | cons first _ ih => simp [batch,oneIff.mpr first,ih]

-- The root implementation and AsRef results are observations. Root
-- comparison and parsing consume the same collected references.
def checkBlock {α : Type} (borrow : α → Bytes) (root : List Bytes → Bytes) (expect : Bytes)
    (a : Bytes) (k : Tags) (items : List α) :=
  let held := items.map borrow
  if rootAgrees (root held) expect then batch a k held else none

theorem blockIff {α} {borrow : α → Bytes} {root expect a k items out} :
    checkBlock borrow root expect a k items = some out ↔
      root (items.map borrow) = expect ∧ FromBlock a k (items.map borrow) out := by
  unfold checkBlock
  dsimp only
  split <;> simp_all [batchIff,rootAgrees]

theorem recordsAppend {a k left right xs ys}
    (before : FromBlock a k left xs) (after : FromBlock a k right ys) :
    FromBlock a k (left ++ right) (xs ++ ys) := by
  induction before with
  | nil => simpa
  | cons h _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons h ih

-- The payload denotes one slice into the retained receipt. The topic
-- buffer is temporary. Decode needs only its already copied marker.
structure Held where
  layout : Layout
  payload : Bytes
  marker : Bytes

def hold (k : Tags) (v : Visit) : Option Held :=
  if paid v.success then
    (selectLayout k v.log.topics v.log.data.length).map fun mode =>
      ⟨mode, v.log.data, v.log.topics[markerSlot]?.getD []⟩
  else none

def Held.record (h : Held) : Record :=
  decode h.layout [[],h.marker] h.payload

theorem holdRecord (k : Tags) (v : Visit) :
    (hold k v).map Held.record = coinVisit k v := by
  unfold hold coinVisit coinRecord
  split
  · cases sel : selectLayout k v.log.topics v.log.data.length with
    | none => rfl
    | some mode => cases mode <;> rfl
  · rfl

def permitsHeld (k : Tags) (v : Visit) := (hold k v).isSome

theorem holdGate (k : Tags) : permitsHeld k = permitsCoin k := by
  funext v
  simp only [permitsHeld,permitsCoin,← holdRecord,Option.isSome_map]

def holdOne (a : Bytes) (k : Tags) (raw : Bytes) : Option (List Held) :=
  let t := readReceipt a (permitsHeld k) raw
  if t.stop = .done then some (t.calls.filterMap (hold k)) else none

theorem holdReceipt (a k raw) :
    (holdOne a k raw).map (List.map Held.record) = one a k raw := by
  simp only [holdOne,holdGate,one]
  split <;> simp [List.map_filterMap,holdRecord]

def holdBatch (a : Bytes) (k : Tags) : List Bytes → Option (List Held)
  | [] => some []
  | raw :: rest => (holdOne a k raw).bind fun head => (holdBatch a k rest).map (head ++ ·)

theorem holdOrdered (a k raws) :
    (holdBatch a k raws).map (List.map Held.record) = batch a k raws := by
  induction raws with
  | nil => rfl
  | cons raw rest ih =>
    rw [holdBatch,batch,← holdReceipt,← ih]
    cases holdOne a k raw <;> cases holdBatch a k rest <;> simp

def holdBlock {α : Type} (borrow : α → Bytes) (root : List Bytes → Bytes) (expect : Bytes)
    (a : Bytes) (k : Tags) (items : List α) :=
  let held := items.map borrow
  if rootAgrees (root held) expect then (holdBatch a k held).map heldOrder else none

theorem deferredBlock {α} (borrow : α → Bytes) (root expect a k items) :
    (holdBlock borrow root expect a k items).map (List.map Held.record) =
      checkBlock borrow root expect a k items := by
  unfold holdBlock checkBlock
  dsimp only
  split
  · rw [Option.map_map]
    exact holdOrdered ..
  · rfl

theorem deferredIff {α} {borrow : α → Bytes} {root expect a k items out} :
    (∃ pending, holdBlock borrow root expect a k items = some pending ∧
      pending.map Held.record = out) ↔
    root (items.map borrow) = expect ∧ FromBlock a k (items.map borrow) out := by
  rw [← blockIff,← deferredBlock,Option.map_eq_some_iff]

-- No consumer runs on block rejection. On success the iterator can
-- stop at the first append error, including when the state tracks a trace.
theorem deferredFold {α σ ε : Type} (borrow : α → Bytes) (root expect a k items)
    (step : σ → Record → Except ε σ) (initial : σ) :
    (holdBlock borrow root expect a k items).map
      (fun pending => pending.foldlM (fun s h => step s h.record) initial) =
    (checkBlock borrow root expect a k items).map (fun rows => rows.foldlM step initial) := by
  rw [← deferredBlock]
  cases holdBlock borrow root expect a k items <;> simp [List.foldlM_map]

#print axioms holdRecord
#print axioms holdGate
#print axioms holdReceipt
#print axioms holdOrdered
#print axioms deferredBlock
#print axioms deferredIff
#print axioms deferredFold

#print axioms emissions
#print axioms emitsLength
#print axioms oneIff
#print axioms failedNoRecords
#print axioms singleDeposit
#print axioms batchIff
#print axioms blockIff
#print axioms recordsAppend

end Ghost.ReceiptRead
