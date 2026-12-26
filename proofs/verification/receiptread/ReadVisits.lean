import ReadTopics

namespace Ghost.ReceiptRead
open HeaderParse

structure Visit where
  index : Nat
  success : Bool
  log : Log
  deriving DecidableEq

inductive Stop where
  | done | malformed | refused
  deriving DecidableEq

-- On success the cursor is the returned count. On error it identifies
-- the next uncompleted log. A visitor that refuses is still called.
structure Trace where
  stop : Stop
  cursor : Nat
  calls : List Visit
  deriving DecidableEq

def prepend (l : List Visit) (t : Trace) : Trace := {t with calls := l ++ t.calls}

def notify (a : Bytes) (s : Bool) (i : Nat) (l : Log) (accept : Visit → Bool) (tail : Trace) :=
  if selected l.address a then
    let v : Visit := ⟨i,s,l⟩
    if accept v then prepend [v] tail else ⟨Stop.refused,i,[v]⟩
  else tail

def takeLog (raw : Bytes) : Option (Log × Bytes) :=
  withField true raw fun item rest => (parseLog item).map fun row => (row,rest)

def Step (xs : Bytes) (l : Log) (tail : Bytes) :=
  ∃ data, Field true xs data tail ∧ LogShape data l

theorem takeLogIff {xs l tail} : takeLog xs = some (l,tail) ↔ Step xs l tail := by
  simp only [takeLog,withFieldIff,Option.map_eq_some_iff,Prod.mk.injEq,logIff]
  constructor
  · rintro ⟨data,rest,body,x,r,rfl,rfl⟩
    exact ⟨data,body,r⟩
  · rintro ⟨data,body,r⟩
    exact ⟨data,tail,body,l,r,rfl,rfl⟩

theorem stepSmaller {xs l tail} (h : Step xs l tail) : tail.length < xs.length := by
  obtain ⟨_,f,_⟩ := h
  exact advances f

-- This relation permits an arbitrary suffix, including malformed bytes.
inductive Prefix : Bytes → List Log → Bytes → Prop where
  | empty (xs : Bytes) : Prefix xs [] xs
  | cons {xs row rest rows tail} (step : Step xs row rest) (more : Prefix rest rows tail) :
      Prefix xs (row::rows) tail

theorem prefixSize {raw rows tail} (h : Prefix raw rows tail) :
    rows.length + tail.length ≤ raw.length := by
  induction h with
  | empty => simp
  | cons step _ ih =>
    have := stepSmaller step
    rw [List.length_cons]
    omega

def events (a : Bytes) (s : Bool) : Nat → List Log → List Visit
  | _,[] => []
  | i,l::ls =>
    let tail := events a s (i+1) ls
    if l.address = a then ⟨i,s,l⟩ :: tail else tail

def Permits (f : Visit → Bool) (vs : List Visit) := ∀ v ∈ vs, f v = true

def scan (a : Bytes) (s : Bool) (f : Visit → Bool) : Nat → Bytes → Nat → Trace
  | 0,xs,i => if xs.isEmpty then ⟨.done,i,[]⟩ else ⟨.malformed,i,[]⟩
  | fuel+1,xs,i =>
    if xs.isEmpty then ⟨.done,i,[]⟩ else
    match takeLog xs with
    | none => ⟨.malformed,i,[]⟩
    | some (row,rest) => notify a s i row f (scan a s f fuel rest (nextLog i))

theorem stepScan {xs row rest fuel} (h : Step xs row rest) (a s f i) :
    scan a s f (fuel+1) xs i = notify a s i row f (scan a s f fuel rest (i+1)) := by
  have lt := stepSmaller h
  have ne : xs.isEmpty = false := by cases xs <;> simp_all
  rw [scan, ne, if_neg (by decide), takeLogIff.mpr h]
  rfl

theorem emitExact {a s f i row tail} (ok : (notify a s i row f tail).stop = .done) :
    tail.stop = .done ∧ (row.address = a → f ⟨i,s,row⟩ = true) := by
  by_cases addr : row.address = a
  · cases c : f ⟨i,s,row⟩ <;> simp_all [notify,selected,prepend]
  · simp_all [notify,selected]

theorem scanLogsSound {a s f fuel raw i} (ok : (scan a s f fuel raw i).stop = .done) :
    ∃ rows, Prefix raw rows [] ∧ Permits f (events a s i rows) := by
  induction fuel generalizing raw i with
  | zero =>
    cases raw with
    | nil => exact ⟨[],.empty _,by simp [Permits,events]⟩
    | cons => contradiction
  | succ n ih =>
    cases raw with
    | nil => exact ⟨[],.empty _,by simp [Permits,events]⟩
    | cons x xs =>
      rw [scan,if_neg (by simp)] at ok
      cases h : takeLog (x::xs) with
      | none => simp [h] at ok
      | some result =>
        obtain ⟨row,rest⟩ := result
        rw [h] at ok
        have passed := emitExact ok
        obtain ⟨rows,p,m⟩ := ih passed.1
        refine ⟨row::rows,.cons (takeLogIff.mp h) p,?_⟩
        rw [events]
        by_cases matchAddr : row.address = a
        · rw [if_pos matchAddr]
          intro v member
          rcases List.mem_cons.mp member with rfl | later
          · exact passed.2 matchAddr
          · exact m v later
        · rw [if_neg matchAddr]
          exact m

theorem scanPrefix {raw rows tail} (p : Prefix raw rows tail) {a s f i fuel}
    (budget : raw.length ≤ fuel) (ok : Permits f (events a s i rows)) :
    scan a s f fuel raw i = prepend (events a s i rows)
      (scan a s f (fuel-rows.length) tail (i+rows.length)) := by
  induction p generalizing i fuel with
  | empty => simp [events,prepend]
  | @cons xs l rest ls tail h _ ih =>
    have lt := stepSmaller h
    cases fuel with
    | zero => omega
    | succ n =>
      have tailOK : Permits f (events a s (i+1) ls) := by
        intro v m
        apply ok
        rw [events]
        split <;> simp [m]
      have more := ih (i := i+1) (fuel := n) (by omega) tailOK
      rw [stepScan h, more, List.length_cons, Nat.succ_sub_succ_eq_sub,
        show i + (ls.length + 1) = i+1+ls.length by omega]
      by_cases addr : l.address = a
      · have also := ok ⟨i,s,l⟩ (by simp [events,addr])
        simp [notify,selected,events,addr,also,prepend]
      · simp [notify,selected,events,addr]

theorem scanLogsComplete {raw rows} (h : Prefix raw rows []) {a s f i fuel}
    (budget : raw.length ≤ fuel) (ok : Permits f (events a s i rows)) :
    scan a s f fuel raw i = ⟨.done,i+rows.length,events a s i rows⟩ := by
  rw [scanPrefix h budget ok]
  cases fuel-rows.length <;> simp [scan,prepend]

def readReceipt (a : Bytes) (f : Visit → Bool) (raw : Bytes) : Trace :=
  match readHead raw with
  | none => ⟨.malformed,0,[]⟩
  | some h => scan a h.success f h.logs.length h.logs 0

theorem receiptIff {a f raw n calls} :
    readReceipt a f raw = ⟨.done,n,calls⟩ ↔
      ∃ h rows, WellFormed raw h ∧ Prefix h.logs rows [] ∧ n = rows.length ∧
        calls = events a h.success 0 rows ∧ Permits f calls := by
  constructor
  · intro e
    unfold readReceipt at e
    split at e
    · simp at e
    next h hh =>
      obtain ⟨rows,p,m⟩ := scanLogsSound (show (scan a h.success f h.logs.length h.logs 0).stop = .done
        from congrArg Trace.stop e)
      rw [scanLogsComplete p (Nat.le_refl _) m,Nat.zero_add] at e
      injection e
      subst n calls
      exact ⟨h,rows,headIff.mp hh,p,rfl,rfl,m⟩
  · rintro ⟨h,rows,u,p,rfl,rfl,m⟩
    rw [readReceipt,headIff.mpr u]
    simpa only [Nat.zero_add] using scanLogsComplete p (Nat.le_refl _) m

#print axioms takeLogIff
#print axioms stepSmaller
#print axioms prefixSize
#print axioms stepScan
#print axioms emitExact
#print axioms scanLogsSound
#print axioms scanPrefix
#print axioms scanLogsComplete
#print axioms receiptIff

end Ghost.ReceiptRead
