import VisitFields

namespace Ghost.DataVisitor
open HeaderParse DataRecovery Recovery
open ReceiptRead (Visit Prefix WellFormed readReceipt)

def trace (o : Inputs) (raw : Bytes) := readReceipt o.account (fun _ => true) raw

-- A malformed suffix ends the list immediately after the visible calls.
-- The eventual user callback may stop earlier than this parse-only trace.
def terminal (t : ReceiptRead.Trace) : List Event :=
  if t.stop = .done then [] else [.bad]

def emitted (o : Inputs) (vs : List Visit) :=
  vs.map (fun v => toEvent o (callback o v))

def packet (o : Inputs) (raw : Bytes) :=
  let t := trace o raw
  emitted o t.calls ++ terminal t

def stream (o : Inputs) (raw : List Bytes) := raw.flatMap (packet o)

theorem emittedAsLogs (o : Inputs) (vs : List Visit) :
    emitted o vs = (vs.map (addressed o)).map decodeLog := by
  simp [emitted,List.map_map,Function.comp_def,decodeEquals]

theorem parseIff {o raw vs} : (trace o raw).stop = .done ∧ (trace o raw).calls = vs ↔
    ∃ h rows, WellFormed raw h ∧ Prefix h.logs rows [] ∧
      vs = ReceiptRead.events o.account h.success 0 rows := by
  constructor
  · rintro ⟨done,rfl⟩
    have t : trace o raw = ⟨.done,(trace o raw).cursor,(trace o raw).calls⟩ := by rw [← done]
    obtain ⟨h,rows,head,logs,_,sent,_⟩ := ReceiptRead.receiptIff.mp t
    exact ⟨h,rows,head,logs,sent⟩
  · rintro ⟨h,rows,head,logs,rfl⟩
    have r : trace o raw = ⟨.done,rows.length,ReceiptRead.events o.account h.success 0 rows⟩ :=
      ReceiptRead.receiptIff.mpr ⟨h,rows,head,logs,rfl,rfl,fun _ _ => rfl⟩
    rw [r]; exact ⟨rfl,rfl⟩

theorem cleanPacket {o raw} (good : Event.bad ∉ packet o raw) :
    (trace o raw).stop = .done ∧
    ∀ v ∈ (trace o raw).calls, callback o v ≠ .bad := by
  have ok : (trace o raw).stop = .done := by
    apply Classical.byContradiction
    intro fail
    simp [packet,terminal,fail] at good
  refine ⟨ok,?_⟩
  intro v mem bad
  apply good
  exact List.mem_append_left _ (List.mem_map.mpr ⟨v,mem,by simp [bad,toEvent]⟩)

theorem cleanStream {o raws} (ok : Event.bad ∉ stream o raws) (raw : Bytes) (here : raw ∈ raws) :
    Event.bad ∉ packet o raw :=
  fun bad => ok (List.mem_flatMap.mpr ⟨raw,here,bad⟩)

theorem validEvents {es : List Event} {s t : Scan} {h target}
    (ok : (readBatch h target s es).1 = some t) : Event.bad ∉ es := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    cases e with
    | bad => contradiction
    | spend => simpa using ih ok
    | append x =>
      cases a : appendEntry s h target x with
      | none => simp [readBatch,a] at ok
      | some next =>
        rw [readBatch,a] at ok
        simpa using ih ok

-- Handle a receipt's visitor calls in order. A failing append terminates
-- before a later malformed log. A successful spend has no return value.
abbrev Batch := Option Scan × Spends

def addSpend (m p : Nat) (b : Batch) : Batch := (b.1,(m,p)::b.2)

def visit (o : Inputs) (h target : Nat) (next : Scan → Batch) :
    Scan → List Visit → Batch
  | s,[] => next s
  | s,v::vs =>
    match callback o v with
    | .bad => (none,[])
    | .append row =>
      match appendEntry s h target (entry o row) with
      | none => (none,[])
      | some t => visit o h target next t vs
    | .spend m p => addSpend (integer m) p (visit o h target next s vs)

def readAll (o : Inputs) (h target : Nat) : Scan → List Bytes → Batch
  | s,[] => (some s,[])
  | s,x::xs =>
    let t := trace o x
    visit o h target (fun next => if t.stop = .done then readAll o h target next xs
                                  else (none,[])) s t.calls

theorem visitBatch (o : Inputs) (h target : Nat) (s : Scan) (vs : List Visit)
    (next : Scan → Batch) (tail : List Event)
    (agree : ∀ state, next state = readBatch h target state tail) :
    visit o h target next s vs = readBatch h target s (emitted o vs ++ tail) := by
  induction vs generalizing s with
  | nil => exact agree s
  | cons v vs ih =>
    rw [visit]
    simp only [emitted,List.map_cons,List.cons_append]
    cases call : callback o v with
    | bad => rfl
    | spend m p => simp only [toEvent,readBatch,ih,addSpend,emitted]
    | append row =>
      simp only [toEvent,readBatch]
      cases a : appendEntry s h target (entry o row) with
      | none => rfl
      | some t => exact ih t

theorem streamBatch (o h target s raws) :
    readAll o h target s raws = readBatch h target s (stream o raws) := by
  induction raws generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [readAll]
    simp only [stream,List.flatMap_cons,packet,List.append_assoc]
    refine visitBatch _ _ _ _ _ _ _ ?_
    intro state
    simp only [terminal]
    split
    · exact ih state
    · rfl

#print axioms emittedAsLogs
#print axioms parseIff
#print axioms cleanPacket
#print axioms cleanStream
#print axioms validEvents
#print axioms visitBatch
#print axioms streamBatch

end Ghost.DataVisitor
