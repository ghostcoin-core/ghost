import CodecHistory

namespace Ghost.EraCodec

-- The decoding functions are arbitrary and deterministic. The archive
-- checker chooses the block and receipt types and its row constructor.
structure Decoding (Header Body Block Group Error : Type) where
  header : Start → Except Error Header
  body : Start → Except Error Body
  block : Header → Body → Block
  receipts : Start → Except Error Group
  total : Nat → Except Error Nat

variable {H B Block Group E α : Type}

def blockAndReceipts (d : Decoding H B Block Group E) (s : Streams Start) :
    Except E (Block × Group) :=
  match d.header s.header with
  | .error e => .error e
  | .ok h =>
    match d.body s.body with
    | .error e => .error e
    | .ok b =>
      let block := d.block h b
      match d.receipts s.receipts with
      | .error e => .error e
      | .ok rs => .ok (block,rs)

def makeRow (d : Decoding H B Block Group E) (make : Nat → Block → Group → Nat → α)
    (index : Nat) (s : Streams Start) : Option α := do
  let pair ← (blockAndReceipts d s).toOption
  let total ← (d.total s.difficulty).toOption
  pure (make index pair.1 pair.2 total)

theorem headerFailure (d : Decoding H B Block Group E) (s : Streams Start) (e : E)
    (failed : d.header s.header = .error e) : blockAndReceipts d s = .error e := by
  simp [blockAndReceipts,failed]

theorem bodyFailure (d : Decoding H B Block Group E) (s : Streams Start) (e : E) (h : H)
    (head : d.header s.header = .ok h) (failed : d.body s.body = .error e) :
    blockAndReceipts d s = .error e := by simp [blockAndReceipts,head,failed]

theorem receiptsFailure (d : Decoding H B Block Group E) (s : Streams Start) (e : E)
    (h : H) (b : B) (head : d.header s.header = .ok h) (body : d.body s.body = .ok b)
    (failed : d.receipts s.receipts = .error e) :
    blockAndReceipts d s = .error e := by simp [blockAndReceipts,head,body,failed]

theorem rowValue (d : Decoding H B Block Group E) (make : Nat → Block → Group → Nat → α)
    (index : Nat) (s : Streams Start) (h : H) (b : B) (rs : Group) (td : Nat)
    (head : d.header s.header = .ok h) (body : d.body s.body = .ok b)
    (group : d.receipts s.receipts = .ok rs) (total : d.total s.difficulty = .ok td) :
    makeRow d make index s = some (make index (d.block h b) rs td) := by
  simp [makeRow,blockAndReceipts,head,body,group,total,Except.toOption]

theorem totalFailure (d : Decoding H B Block Group E) (make : Nat → Block → Group → Nat → α)
    (index : Nat) (s : Streams Start) (e : E) (failed : d.total s.difficulty = .error e) :
    makeRow d make index s = none := by
  unfold makeRow
  cases blockAndReceipts d s <;> simp [failed,Except.toOption]

-- A file observation is complete only with a final stop. Archive count,
-- integrity and chain checks belong to the caller.
def collect (decode : Nat → Streams Start → Option α) : List Output → Option (List α)
  | [] => none
  | ⟨true,_,i,none,some s⟩::tail => do
    let row ← decode i s
    let rest ← collect decode tail
    pure (row::rest)
  | [⟨false,_,_,none,none⟩] => some []
  | _ => none

theorem exactlyOneStop (decode : Nat → Streams Start → Option α)
    (outputs : List Output) (rows : List α) (ok : collect decode outputs = some rows) :
    outputs.length = rows.length + 1 := by
  induction outputs generalizing rows with
  | nil => cases ok
  | cons out tail ih =>
    rcases out with ⟨more,n,i,error,value⟩
    cases more with
    | false =>
      cases tail <;> cases error <;> cases value <;> simp [collect] at ok
      subst rows
      rfl
    | true =>
      cases error <;> cases value <;> simp only [collect] at ok <;> try contradiction
      obtain ⟨row,_,other⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rest,got,eq⟩ := Option.bind_eq_some_iff.mp other
      cases eq
      simp [ih rest got]

theorem sameRows (decode : Nat → Streams Start → Option α) (start : Nat) (calls : List Call) :
    collect decode (run true none start calls) = collect decode (reference start calls) := by
  rw [sameTrace]

theorem samePairedRows (d : Decoding H B Block Group E)
    (make : Nat → Block → Group → Nat → α) (start : Nat) (calls : List Call) :
    collect (makeRow d make) (run true none start calls) =
    collect (makeRow d make) (reference start calls) := sameRows _ _ _

#print axioms headerFailure
#print axioms bodyFailure
#print axioms receiptsFailure
#print axioms rowValue
#print axioms totalFailure
#print axioms exactlyOneStop
#print axioms sameRows
#print axioms samePairedRows

end Ghost.EraCodec
