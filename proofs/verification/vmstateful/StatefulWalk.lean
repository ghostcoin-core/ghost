import StatefulTable
import StatefulOwnership

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.VMCalls (Work copyRun)
open Ghost.Rollback (Reference Account)

-- The subset shared by the two non-aliasing frames excludes operations
-- with additional account, origin, digest, creation or host effects.
def localInstruction : Instruction → Bool
  | .invoke _ | .release | .outside | .inspect _
  | .sized .extCopy | .sized .digest
  | .plain (.source .origin) _ | .plain (.source .selfBalance) _ => false
  | _ => true

def allowed (b : Nat) :=
  b < 256 && ![32,49,50,59,60,63,71,240,241,242,244,245,250,255].contains b

theorem localRows :
    (List.range 256).all (fun n => allowed n == localInstruction (decode n)) ∧
    ((List.range 256).filter (fun n => allowed n && decode n != .invalid)).length = 132 ∧
    ((List.range 256).filter (fun n => allowed n && decode n == .invalid)).length = 110 :=
  by decide +kernel

theorem localDispatch (p : Program) (s : Machine) :
    allowed (opcode p s) = localInstruction (decode (opcode p s)) :=
  beq_iff_eq.mp (List.all_eq_true.mp localRows.1 _ (List.mem_range.mpr (index p s)))

def denied (ro : Bool) (p : Program) (s : Machine) :=
  ro && writes.contains (opcode p s)

def writer : Instruction → Bool
  | .store | .plain .tstore _ => true
  | .sized op => op.topics.isSome
  | _ => false

theorem protectedRows : writes = [85,93,160,161,162,163,164] ∧
    (List.range 256).all (fun n => !allowed n ||
      ((writer (decode n) == writes.contains n) && decide (decode n ≠ .outside))) := by decide +kernel

theorem writerExact (p : Program) (s : Machine) (member : allowed (opcode p s)) :
    writer (decode (opcode p s)) = writes.contains (opcode p s) ∧ decode (opcode p s) ≠ .outside := by
  have claim := List.all_eq_true.mp protectedRows.2 _ (List.mem_range.mpr (index p s))
  simpa [member] using claim

-- Only local handlers occur between the three frame boundaries. An
-- attempted static write is terminal and cannot occur in a prefix.
structure Part where
  last : Machine
  events : List Event
  costs : List Nat
  body : Work

def add (p : Program) (a : Nat) (s : Machine) (tail : Part) : Part :=
  ⟨tail.last,event p s :: tail.events,price p s :: tail.costs,.pair (actions p a s) tail.body⟩

def walk (p : Program) (a : Nat) (ro : Bool) : Nat → Machine → Option Part
  | 0,s => some ⟨s,[],[],.skip⟩
  | n+1,s =>
    if !allowed (opcode p s) || denied ro p s then none else
    match step p s with
    | .halt _ => none
    | .next t => (walk p a ro n t).map (add p a s)

structure Profile (p : Program) : Prop where
  width : p.code.length+32 < 2^63
  covered : Covered p

structure Walked (p : Program) (a budget : Nat) (s : Machine) (x : Part) : Prop where
  valid : Valid p budget x.last
  charged : x.costs.sum + x.last.gas = s.gas
  count : x.costs.length = x.events.length
  bound : x.events.length + x.last.gas ≤ s.gas
  locations : ∀ e ∈ x.events, Location p e ∧ x.last.gas < e.gas ∧ e.gas ≤ s.gas
  decreasing : x.events.Pairwise (fun e u => u.gas < e.gas)
  toll : logGas x.last.world.logs ≤ logGas s.world.logs + x.costs.sum
  preserved : Preserves s.world x.last.world
  edits : owned a x.body
  mirror : ∀ {base : Account} {r : Reference}, Mirror p a base s.world (view r) →
    Mirror p a base x.last.world (view (copyRun r x.body))

variable {p : Program} {a budget n : Nat} {ro : Bool} {s t : Machine} {x : Part}

theorem walked (profile : Profile p) (ok : Valid p budget s)
    (replayed : walk p a ro n s = some x) :
    Walked p a budget s x ∧ x.events.length = n := by
  induction n generalizing s x with
  | zero =>
    cases replayed
    exact ⟨⟨ok,Nat.zero_add _,rfl,Nat.le_of_eq (Nat.zero_add _),by simp,.nil,by simp,
      same rfl rfl,rfl,fun sync => sync⟩,rfl⟩
  | succ n ih =>
    simp only [walk] at replayed
    split at replayed
    · contradiction
    split at replayed
    · contradiction
    next t move =>
      obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp replayed
      have proper := stepExact profile.width profile.covered ok
      have fee := paidStep ok
      have progress := progress p s
      rw [move] at proper fee progress
      change t.gas + price p s = s.gas at fee
      obtain ⟨ready,less,_⟩ := proper
      obtain ⟨done,count⟩ := ih ready rest
      refine ⟨⟨done.valid,?_,congrArg Nat.succ done.count,?_,?_,?_,?_,
        join progress done.preserved,?_,?_⟩,congrArg Nat.succ count⟩
      · simp only [add,List.sum_cons,Nat.add_assoc,done.charged]
        exact (Nat.add_comm _ _).trans fee
      · have bound := done.bound
        simp only [add,List.length_cons]
        omega
      · intro e here
        rcases List.mem_cons.mp here with rfl|later
        · exact ⟨location profile.width ok,Nat.lt_of_le_of_lt (Nat.le_of_add_left_le done.bound) less,
            Nat.le_refl _⟩
        obtain ⟨safe,after,before⟩ := done.locations _ later
        exact ⟨safe,after,Nat.le_trans before (Nat.le_of_lt less)⟩
      · refine List.pairwise_cons.mpr ⟨?_,done.decreasing⟩
        intro e here
        exact Nat.lt_of_le_of_lt (done.locations e here).2.2 less
      · have charged := logStep ok
        rw [move] at charged
        change logGas t.world.logs ≤ _ at charged
        have paid := done.toll
        simp only [add,List.sum_cons]
        omega
      · simp only [add,owned,ownedStep,done.edits,Bool.and_self]
      · intro base r sync
        have head := mirrorStep sync ok
        rw [move] at head
        exact done.mirror head

-- A static SSTORE can already have marked the slot and quoted a refund
-- before the handler rejects it. No storage write or log append follows.
def deniedWork (p : Program) (a : Nat) (s : Machine) : Work :=
  let key := VMMemory.back s.vm.stack 0
  if opcode p s = 85 then
    VMCalls.storeWork s.gas true (focus p key s.world.slots).cell (VMMemory.back s.vm.stack 1)
      s.world.counter a key (decide (key ∈ s.world.warm))
  else .skip

structure Frame where
  halt : Halt
  events : List Event
  costs : List Nat
  body : Work
  protection : Bool

def done (p : Program) (a : Nat) (x : Part) (h : Halt) : Frame :=
  ⟨h,x.events ++ [event p x.last],x.costs ++ [endCost p x.last h],
    .pair x.body (actions p a x.last),false⟩

-- Invalid is the existing full-forfeiture tag. The separate protection
-- bit distinguishes this case from an invalid opcode.
def protectedEnd (p : Program) (a : Nat) (x : Part) : Frame :=
  ⟨⟨.invalid,0,x.last.world,[]⟩,x.events ++ [event p x.last],
    x.costs ++ [x.last.gas],.pair x.body (deniedWork p a x.last),true⟩

def finish (p : Program) (a : Nat) (ro : Bool) (x : Part) : Option Frame :=
  if !allowed (opcode p x.last) then none else
  match step p x.last with
  | .halt h => some (done p a x h)
  | .next _ => if denied ro p x.last then some (protectedEnd p a x) else none

def play (p : Program) (a : Nat) (ro : Bool) (n : Nat) (s : Machine) :=
  (walk p a ro n s).bind (finish p a ro)

end Ghost.VMStateful

#print axioms Ghost.VMStateful.localRows
#print axioms Ghost.VMStateful.localDispatch
#print axioms Ghost.VMStateful.protectedRows
#print axioms Ghost.VMStateful.writerExact
#print axioms Ghost.VMStateful.walked
