import BackedInput
import ReceiptEncoding

/- Ordinary deposits. Project the destination, value, call data and the
   receipt log. The sender and signed envelope are supplied by the
   transaction layer. Use the node's 16-byte lookup tag and salt. -/
namespace Ghost.Opening
open Journal

structure Deposit where
  kind : Kind
  fp : Digest
  salt : Fin saltWidth → Fin 256
  note : Fin sizeNote → Fin 256
  lookup : Fin lookupWidth → Fin 256
  value : Nat

def Deposit.entry (d : Deposit) := match d.kind with
  | .coinV2 => commitEntry
  | .dataV2 => dataEntry

def Deposit.payload (d : Deposit) :=
  fixed 2 commitVersion ++ rawBytes d.fp ++ rawBytes d.salt ++ rawBytes d.note ++ rawBytes d.lookup

def Deposit.ok (d : Deposit) :=
  (∃ i, d.fp i ≠ 0) ∧ (∃ i, d.lookup i ≠ 0) ∧
  match d.kind with
  | .coinV2 => 0 < d.value ∧ d.value < 2^96
  | .dataV2 => d.value = nodeReserve

def Deposit.leaf (d : Deposit) (K : Hash) := nodeLeaf K d.kind d.fp d.value

theorem depositSizes (d : Deposit) :
    commitVersion = 3 ∧ saltWidth = 16 ∧ sizeNote = 380 ∧ lookupWidth = 16 ∧
    d.payload.length = 446 := by
  simp only [Deposit.payload,fixed,rawBytes,List.length_append,List.length_ofFn]
  decide +kernel

theorem depositEntry {d e : Deposit} (h : d.entry = e.entry) : d.kind = e.kind := by
  unfold Deposit.entry at h
  cases a : d.kind <;> cases b : e.kind <;> try rfl
  all_goals simp [a,b,commitEntry,dataEntry] at h

theorem sameArray {n} {x y : Fin n → Fin 256} (h : rawBytes x = rawBytes y) : x = y := by
  have z := vectorInjective h
  exact funext (fun i => Fin.ext (congrFun z i))

theorem payloadUnique {d e : Deposit} (a : d.entry = e.entry)
    (v : d.value = e.value) (h : d.payload = e.payload) : d = e := by
  have k := depositEntry a
  unfold Deposit.payload at h
  obtain ⟨left,tag⟩ := List.append_inj h (by simp only [List.length_append,rawBytes,List.length_ofFn])
  obtain ⟨left,note⟩ := List.append_inj left (by simp only [List.length_append,rawBytes,List.length_ofFn])
  obtain ⟨left,salt⟩ := List.append_inj left (by simp only [List.length_append,rawBytes,List.length_ofFn])
  have fp := List.append_cancel_left left
  have z := sameArray fp
  have t := sameArray tag
  have n := sameArray note
  have s := sameArray salt
  cases d; cases e
  simp only [Deposit.mk.injEq]
  exact ⟨k,z,s,n,t,v⟩

def Deposit.emitter (d : Deposit) := match d.kind with
  | .coinV2 => coinTree
  | .dataV2 => dataTree

def Deposit.tag (d : Deposit) := match d.kind with
  | .coinV2 => coinDepositTag
  | .dataV2 => dataDepositTag

def Deposit.logAmount (d : Deposit) := match d.kind with
  | .coinV2 => fixed 32 d.value
  | .dataV2 => []

def Deposit.logData (d : Deposit) (K : Hash) (p : Location) :=
  fixed 4 p.tree ++ fixed 4 p.position ++ rawBytes (d.leaf K) ++ d.logAmount ++
    rawBytes d.note ++ rawBytes d.salt

theorem receiptSizeOfDeposit (d : Deposit) (K : Hash) (p : Location) :
    (d.logData K p).length = (if d.kind = .coinV2 then 468 else 436) := by
  unfold Deposit.logData Deposit.logAmount
  cases d.kind <;> simp only [fixed,rawBytes,List.length_append,List.length_ofFn,List.length_nil] <;>
    decide +kernel

-- Receipt equality exposes the effect of a commit, including the note
-- and public salt. There is no lookup tag in this log.
theorem depositUnique {d e : Deposit} {K} {p q : Location}
    (ok : d.ok) (good : e.ok) (left : p.valid) (right : q.valid)
    (who : d.emitter = e.emitter) (same : d.logData K p = e.logData K q) :
    p = q ∧ d.kind = e.kind ∧ d.leaf K = e.leaf K ∧ d.value = e.value ∧
      d.note = e.note ∧ d.salt = e.salt := by
  have k : d.kind = e.kind := by
    unfold Deposit.emitter at who
    cases a : d.kind <;> cases b : e.kind <;> try rfl
    all_goals simp [a,b,coinTree,dataTree] at who
  unfold Deposit.logData at same
  have len : d.logAmount.length = e.logAmount.length := by
    unfold Deposit.logAmount
    rw [k]
    cases e.kind <;> simp [fixed]
  obtain ⟨head,salt⟩ := List.append_inj same (by simp only [List.length_append,fixed,rawBytes,List.length_ofFn,len])
  obtain ⟨head,note⟩ := List.append_inj head (by simp only [List.length_append,fixed,rawBytes,List.length_ofFn,len])
  obtain ⟨head,amt⟩ := List.append_inj head (by simp only [List.length_append,fixed,rawBytes,List.length_ofFn])
  obtain ⟨head,leaf⟩ := List.append_inj head (by simp only [fixed,List.length_append,List.length_ofFn])
  obtain ⟨tree,pos⟩ := List.append_inj head (by simp only [fixed,List.length_ofFn])
  have loc : p = q := by
    have l := locationFormat left
    have r := locationFormat right
    have t := fixedSame (n := 4) l.2.2.2.1 r.2.2.2.1 tree
    have i := fixedSame (n := 4) l.2.2.2.2 r.2.2.2.2 pos
    cases p; cases q
    simp only [Location.mk.injEq]
    exact ⟨t,i⟩
  refine ⟨loc,k,sameArray leaf,?_,sameArray note,sameArray salt⟩
  have a := ok.2.2
  have b := good.2.2
  unfold Deposit.logAmount at amt
  rw [← k] at b amt
  cases g : d.kind with
  | coinV2 =>
    rw [g] at a b amt
    exact fixedSame (n := 32) (Nat.lt_trans a.2 (by decide))
      (Nat.lt_trans b.2 (by decide)) amt
  | dataV2 =>
    rw [g] at a b
    exact Eq.trans a (Eq.symm b)

end Ghost.Opening
#print axioms Ghost.Opening.depositSizes
#print axioms Ghost.Opening.depositEntry
#print axioms Ghost.Opening.payloadUnique
#print axioms Ghost.Opening.receiptSizeOfDeposit
#print axioms Ghost.Opening.depositUnique
