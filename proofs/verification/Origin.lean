import Deposit
import SampleValues

namespace Ghost.Opening

def DepositBytes.view (raw : Nat) (start n : Nat) : Fin n → Fin 256 :=
  fun j => Sample.byteAt raw (start + j.val)

def DepositBytes.integer (raw n : Nat) :=
  readBE (fun i => (Sample.byteAt raw i).val) n

def DepositBytes.decode (s : DepositBytes) (k : Kind) : Deposit :=
  ⟨k,view s.payload 2 32,view s.payload 34 saltWidth,view s.payload (34+saltWidth) sizeNote,
    view s.payload (34+saltWidth+sizeNote) lookupWidth,integer s.amountWord 32⟩

def DepositBytes.loc (s : DepositBytes) : Location :=
  ⟨integer s.logData 4,integer (s.logData >>> 32) 4⟩

def DepositBytes.recorded (s : DepositBytes) : Digest := view s.logData 8 32

def DepositBytes.request (s : DepositBytes) (d : Deposit) :=
  d.entry = integer s.entry 20 ∧ d.value = integer s.amountWord 32 ∧
    d.payload = rawBytes (view s.payload 0 446) ∧ d.ok

def DepositBytes.report (s : DepositBytes) (K : Hash) (d : Deposit) :=
  s.loc.valid ∧ d.emitter.toNat = integer s.emitter 20 ∧
    K d.tag = Sample.packed s.topic ∧ d.leaf K = s.recorded ∧
    d.logData K s.loc = rawBytes (view s.logData 0 (if d.kind = .coinV2 then 468 else 436))

theorem recordedDeposit {s : DepositBytes} {K d p} (h : s.report K d)
    (valid : Location.valid p) (canonical : s.request d)
    (entry : Deposit) (good : entry.ok) (same : entry.emitter = d.emitter)
    (report : entry.logData K p = d.logData K s.loc) :
    p = s.loc ∧ entry.kind = d.kind ∧ entry.leaf K = s.recorded ∧
    entry.value = DepositBytes.integer s.amountWord 32 := by
  have eq := depositUnique good canonical.2.2.2 valid h.1 same report
  exact ⟨eq.1,eq.2.1,eq.2.2.1.trans h.2.2.2.1,eq.2.2.2.1.trans canonical.2.1⟩

theorem depositDispatch {s : DepositBytes} {d e} (p : s.request d) (q : s.request e) : d = e :=
  payloadUnique (p.1.trans q.1.symm) (p.2.1.trans q.2.1.symm) (p.2.2.1.trans q.2.2.1.symm)

theorem originAmount {d : Deposit} {t : Terms} (valid : d.ok) (value : d.value = t.value) :
    d.value = t.locked d.kind ∧ t.locked d.kind < 256^32 := by
  have ok := valid.2.2
  cases k : d.kind with
  | coinV2 =>
    rw [k] at ok
    refine ⟨value,?_⟩
    rw [Terms.locked,← value]
    exact Nat.lt_trans ok.2 (by decide)
  | dataV2 =>
    rw [k] at ok
    exact ⟨ok,by change nodeReserve < 256^32; decide⟩

-- A deposit observation supplies the fingerprint, amount, position
-- and leaf. An authenticated path for that position may be at a later
-- root. It must be for the same tree on the selected history.
theorem depositWitness {K s d t u path}
    (request : DepositBytes.request s d) (report : s.report K d)
    (msg : d.value = Terms.value t) (kind : d.kind = Use.kind u)
    (member : MemberRows K u)
    (atIndex : Path.pos path nodeDepth = s.loc.position)
    (spending : u.path.pos nodeDepth = s.loc.position) (sizes : Sized path nodeDepth)
    (root : path.fold K (treeDomain u.kind) s.recorded nodeDepth = u.packet.digest nodeRoot)
    (paths : PathBinding K (treeDomain u.kind) nodeDepth path u.path
      s.recorded (u.input.commitment K))
    (bind : Agrees K (u.input.message K) (depositFields d.kind d.fp d.value)) :
    Funded K t d.fp u s.loc path := by
  obtain ⟨eq,range⟩ := originAmount request.2.2.2 msg
  have leaf := report.2.2.2.1
  unfold Deposit.leaf at leaf
  rw [eq,kind] at leaf bind
  rw [kind] at range
  refine ⟨member,report.1,atIndex,spending,sizes,?_,?_,range,bind⟩
  · rw [originalLeaf,leaf]
    exact root
  · rw [originalLeaf,leaf]
    exact paths

end Ghost.Opening
#print axioms Ghost.Opening.recordedDeposit
#print axioms Ghost.Opening.depositDispatch
#print axioms Ghost.Opening.originAmount
#print axioms Ghost.Opening.depositWitness
