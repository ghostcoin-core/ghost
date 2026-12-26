import HistoryRecordSalt

namespace Ghost.HistoryRecords

def forSizing : Event → Option Entry
  | .item x => some x
  | _ => none

def asReceipts (rs : Input) : Receipts :=
  rs.mapIdx fun i receipt =>
    (receipt.getD []).mapIdx fun j log => log.map (Entry.mk i j)

-- Project the very same order and stop points used by the two nested
-- loops in readRows, including position reset on every new receipt.
theorem sizingProjection (rs : Input) :
    (events rs).map forSizing = flatten 0 (asReceipts rs) := by
  have inner (i : Nat) (logs : List (Option Header)) :
      (logs.mapIdx fun j log => match log with
       | none => Event.missing ⟨i,some j⟩
       | some h => .item ⟨i,j,h⟩).map forSizing =
      logs.mapIdx fun j log => log.map (Entry.mk i j) := by
    rw [List.mapIdx_eq_zipIdx_map,List.mapIdx_eq_zipIdx_map,List.map_map]
    apply List.map_congr_left
    rintro ⟨log,j⟩ _
    cases log <;> rfl
  unfold events asReceipts
  rw [List.mapIdx_eq_zipIdx_map,List.mapIdx_eq_zipIdx_map]
  generalize rs.zipIdx = rows
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    rcases a with ⟨receipt,i⟩
    simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
    cases receipt with
    | none => rfl
    | some logs =>
      cases logs with
      | nil => rfl
      | cons x xs =>
        simp only [Option.getD_some]
        simp only [List.mapIdx_cons,flatten,List.drop_zero]
        congr 1
        have matched := inner i (x::xs)
        simp only [List.mapIdx_cons] at matched
        exact matched

theorem sameSizing (rs : Input) :
    readRows 0 0 0 (asReceipts rs) =
      space (inspected 0 0 ((events rs).map forSizing)) := by
  rw [sizingProjection,fromOffset,Nat.zero_add]

#print axioms sizingProjection
#print axioms sameSizing

inductive Reply where
  | records (out : List Output)
  | failure (whereAt : Fault)
  deriving DecidableEq

def prepend (out : List Output) : Reply → Reply
  | .records rows => .records (out ++ rows)
  | .failure p => .failure p

-- The direct, single-pass ordered specification with no sizing.
def direct : List Event → Reply
  | [] => .records []
  | .gap::xs => direct xs
  | .missing p::_ => .failure p
  | .item x::xs =>
    match route x.header with
    | none => .failure ⟨x.receipt,some x.index⟩
    | some ps => prepend (emit x ps) (direct xs)

-- A sizing probe may inspect metadata before a missing pointer. It
-- cannot read past one, even though an empty receipt continues decoding.
def walk (g : Growth) : Buffer → List Event → Reply
  | b,[] => .records b.rows
  | b,.gap::xs => walk g b xs
  | _,.missing p::_ => .failure p
  | b,.item x::xs =>
    if ignored x.header then walk g b xs
    else
      let scan := inspected 0 0 (some x :: xs.map forSizing)
      let ready := if plan b.rows.length b.capacity then reserve g b scan else b
      match route x.header with
      | none => .failure ⟨x.receipt,some x.index⟩
      | some ps => walk g (push g ready (emit x ps)) xs

def runAPI (g : Growth) (rs : Input) := walk g empty (events rs)

theorem stopAtMissing (xs ys : List Event) (p : Fault) (n s : Nat) :
    inspected n s ((xs ++ .missing p::ys).map forSizing) =
      inspected n s (xs.map forSizing) := by
  induction xs generalizing n s with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | missing | gap => rfl
    | item x =>
      simp only [List.cons_append,List.map_cons,forSizing,inspected]
      rw [ih,ih]

theorem prependRows (a b : List Output) (r : Reply) :
    prepend a (prepend b r) = prepend (a ++ b) r := by
  cases r <;> simp [prepend]

theorem sameWalk (g : Growth) (b : Buffer) (xs : List Event) :
    walk g b xs = prepend b.rows (direct xs) := by
  induction xs generalizing b with
  | nil => simp [walk,direct,prepend]
  | cons a xs ih =>
    cases a with
    | gap => exact ih b
    | missing => rfl
    | item x =>
      rw [walk,direct]
      cases skip : ignored x.header with
      | true =>
        rw [ignoredOutput _ skip]
        simp [ih,emit,prependRows]
      | false =>
        cases value : route x.header with
        | none => rfl
        | some ps =>
          cases plan b.rows.length b.capacity <;>
            simp [ih,push,preserve,prependRows]

theorem apiOrder (g : Growth) (rs : Input) :
    runAPI g rs = direct (events rs) := by
  rw [runAPI,sameWalk]
  cases direct (events rs) <;> simp [prepend,empty]

def ordinary : Option Entry → Event
  | none => .gap
  | some x => .item x

def report : Result → Reply
  | .records out => .records out
  | .error i j => .failure ⟨i,some j⟩

theorem orderedPrefix (front : Tape) (suffix : List Event) :
    direct (front.map ordinary ++ suffix) =
    match original front with
    | .records out => prepend out (direct suffix)
    | .error i j => .failure ⟨i,some j⟩ := by
  induction front with
  | nil => cases d : direct suffix <;> simp [original,d,prepend]
  | cons a xs ih =>
    cases a with
    | none => exact ih
    | some x =>
      simp only [List.map_cons,List.cons_append,ordinary,direct,original]
      cases r : route x.header with
      | none => rfl
      | some ps =>
        rw [ih]
        cases original xs <;> cases direct suffix <;> simp [prepend,before]

theorem noMissing (g : Growth) (xs : Tape) :
    walk g empty (xs.map ordinary) = report (consume g empty xs).result := by
  rw [sameWalk,originalOrder]
  have front := orderedPrefix xs []
  rw [List.append_nil] at front
  rw [front]
  cases original xs <;> simp [direct,prepend,report,empty]

theorem orderedRefusal (g : Growth) (b : Buffer) (front : Tape) (suffix : List Event)
    (p : Fault) :
    walk g b (front.map ordinary ++ .missing p :: suffix) =
    match original front with
    | .records _ => .failure p
    | .error i j => .failure ⟨i,some j⟩ := by
  rw [sameWalk,orderedPrefix]
  cases original front <;> rfl

#print axioms stopAtMissing
#print axioms prependRows
#print axioms sameWalk
#print axioms apiOrder
#print axioms orderedPrefix
#print axioms noMissing
#print axioms orderedRefusal

end Ghost.HistoryRecords
