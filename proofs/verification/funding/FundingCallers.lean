import FundingDecision

namespace Ghost.Funding

/-- The draft gates are separate from CommitFunding::new. Here recovered
    summarizes successful parse, note checks and exact public reconstruction. -/
theorem approved (i j : Intent) (chain amount : Nat) (reserved recovered : Bool) :
    approval i chain amount reserved recovered = .ok j ↔
    0 < i.value ∧ reserved = false ∧ chain = i.chain ∧ amount = i.value ∧
    recovered = true ∧ i = j := by
  cases reserved <;> cases recovered <;> simp [approval, Nat.pos_iff_ne_zero] <;> grind

theorem intentFirst (i : Intent) (chain amount : Nat) (h : i.value ≠ 0) (recovered : Bool) :
    approval i chain amount false recovered = .error .intent ↔
    chain ≠ i.chain ∨ amount ≠ i.value := by
  cases recovered <;> simp [approval,h] <;> grind

theorem coinAmount {value chain requested amount : Nat} {payload : Bytes}
    {reserved recovered : Bool} {i : Intent} {t : Terms} {r : Request}
    (valid : amountOf value = some value)
    (approvedCoin : approval (coinIntent chain value payload) requested amount reserved recovered = .ok i)
    (fits : t.fits) (ok : quote i t = .ok r) :
    r.tx.chain = requested ∧ r.tx.destination = some coinEntry ∧ r.tx.value = amount ∧
    0 < r.tx.value ∧ r.tx.value < 2^96 ∧ r.tx.payload = payload := by
  obtain ⟨pos,_,rfl,rfl,_,rfl⟩ := (approved _ _ _ _ _ _).mp approvedCoin
  obtain ⟨_,ch,_,_,_,_,dest,val,data,_⟩ := exactFields fits ok
  rw [val]
  exact ⟨ch,dest,rfl,pos,((amounts _ _).mp valid).1,data⟩

theorem dataAmount {chain : Nat} {payload : Bytes} {t : Terms} {r : Request}
    (fits : t.fits) (ok : quote (dataIntent chain payload) t = .ok r) :
    r.tx.chain = chain ∧ r.tx.destination = some dataEntry ∧
    r.tx.value = 250000000000000000 ∧ r.tx.payload = payload := by
  obtain ⟨_,ch,_,_,_,_,dest,val,data,_⟩ := exactFields fits ok
  exact ⟨ch,dest,val,data⟩

theorem separatePayments {chain c amount : Nat} {p q : Bytes} {t u : Terms} {r : Request}
    (ft : t.fits) (fu : u.fits) (coin : quote (coinIntent c amount p) t = .ok r) :
    quote (dataIntent chain q) u ≠ .ok r := by
  intro data
  exact addresses.2.2.1 (congrArg Intent.entry (uniqueIntent ft fu coin data).1)

theorem fundingFirst (e : Fault) (note : Option FileNote) (content : FileNote)
    (copy : Option CopyVerdict) (read : Nat → Result Unit (Option Bytes)) :
    fromFile (.error e) note content copy = .error (.funding e) ∧
    fromReader (.error e) note read = .error (.funding e) := ⟨rfl,rfl⟩

theorem backupFirst (r : Request) (content : FileNote)
    (copy : Option CopyVerdict) (read : Nat → Result Unit (Option Bytes)) :
    fromFile (.ok r) none content copy = .error .backup ∧
    fromReader (.ok r) none read = .error .backup := ⟨rfl,rfl⟩

theorem lengthBeforeCopy (r : Request) (n content : FileNote) (copy : Option CopyVerdict)
    (mismatch : n.len ≠ content.len) :
    fromFile (.ok r) (some n) content copy = .error .content := by
  simp [fromFile, afterBackup, mismatch]

theorem parseBeforeFingerprint (r : Request) (n content : FileNote) (err : Nat) (openErr : Option Nat)
    (same : n.len = content.len) :
    fromFile (.ok r) (some n) content (some ⟨some err,openErr⟩) = .error (.copy err) := by
  simp [fromFile,afterBackup,same]

theorem fingerprintBeforeOpen (r : Request) (n content : FileNote) (openErr : Option Nat)
    (same : n.len = content.len) (wrong : n.fingerprint ≠ content.fingerprint) :
    fromFile (.ok r) (some n) content (some ⟨none,openErr⟩) = .error .content := by
  simp [fromFile,afterBackup,same,wrong]

theorem openFailure (r : Request) (n : FileNote) (err : Nat) :
    fromFile (.ok r) (some n) n (some ⟨none,some err⟩) = .error (.copy err) := by
  simp [fromFile,afterBackup]

theorem fileAccepted (q : Quote) (note : Option FileNote) (content : FileNote)
    (copy : Option CopyVerdict) (r : Request) :
    fromFile q note content copy = .ok r ↔ q = .ok r ∧ note = some content ∧
      (copy = none ∨ copy = some ⟨none,none⟩) := by
  cases q <;> cases note <;> simp [fromFile,afterBackup]
  rename_i request n
  cases n
  cases content
  cases copy with
  | none => simp <;> grind
  | some copy =>
    rcases copy with ⟨_ | p, _ | o⟩ <;> simp <;> grind

theorem readerAccepted (q : Quote) (note : Option FileNote)
    (read : Nat → Result Unit (Option Bytes)) (r : Request) :
    fromReader q note read = .ok r ↔ q = .ok r ∧
      ∃ n, note = some n ∧ read n.len = .ok (some n.fingerprint) := by
  cases q <;> cases note <;> simp [fromReader,afterBackup]
  rename_i request n
  cases read n.len <;> simp <;> grind

theorem readerFailure (r : Request) (n : FileNote) (read : Nat → Result Unit (Option Bytes))
    (io : read n.len = .error ()) :
    fromReader (.ok r) (some n) read = .error .read := by
  simp [fromReader,afterBackup,io]

theorem readerShort (r : Request) (n : FileNote) (read : Nat → Result Unit (Option Bytes))
    (missing : read n.len = .ok none) :
    fromReader (.ok r) (some n) read = .error .content := by
  simp [fromReader,afterBackup,missing]

theorem checkedData {chain : Nat} {payload : Bytes} {t : Terms} {r : Request}
    {note : Option FileNote} {content : FileNote} {copy : Option CopyVerdict}
    (fits : t.fits) (ok : fromFile (quote (dataIntent chain payload) t) note content copy = .ok r) :
    r.tx.value = reserve ∧ r.tx.destination = some dataEntry ∧ note = some content ∧
    r.debit = reserve + t.fee * r.tx.gas ∧ r.debit ≤ t.limit := by
  obtain ⟨base,same,_⟩ := (fileAccepted _ _ _ _ _).mp ok
  obtain ⟨_,_,_,_,_,fee,dest,val,_,_,debit,cap⟩ := exactFields fits base
  rw [val,fee] at debit
  exact ⟨val,dest,same,debit,cap⟩

def reconstructed (o : OpenChecks) :=
  o.parsed = true ∧ o.decrypted = true ∧ o.capsuleEmpty = true ∧
  o.leafMatches = true ∧ o.payloadMatches = true

def dataFields (c : DataChecks) :=
  c.tagMatches = true ∧ c.number = 0 ∧ c.noteAmount = 0 ∧ c.ruleEmpty = true ∧
  c.fingerprintPresent = true ∧ c.lookupPresent = true

theorem coinRebuilt (o : OpenChecks) (matchesNote : Bool) :
    recoveredCoin o matchesNote = true ↔ reconstructed o ∧ matchesNote = true := by
  simp [recoveredCoin,reconstructed]
  grind

theorem dataRebuilt (o : OpenChecks) (c : DataChecks) (n m : FileNote) :
    recoveredData o c n = some m ↔ reconstructed o ∧ dataFields c ∧ n = m := by
  simp [recoveredData,reconstructed,dataFields]
  grind

theorem publicCoin (i j : Intent) (chain amount : Nat) (reserved matchesNote : Bool)
    (o : OpenChecks) :
    approval i chain amount reserved (recoveredCoin o matchesNote) = .ok j ↔
    0 < i.value ∧ reserved = false ∧ chain = i.chain ∧ amount = i.value ∧
    (reconstructed o ∧ matchesNote = true) ∧ i = j := by
  rw [approved,coinRebuilt]

theorem fileAndPayment (chain : Nat) (payload : Bytes) (t : Terms) (fits : t.fits)
    (o : OpenChecks) (c : DataChecks) (n m : FileNote) (copy : Option CopyVerdict) (r : Request) :
    fromFile (quote (dataIntent chain payload) t) (recoveredData o c n) m copy = .ok r ↔
      (ready (dataIntent chain payload) t ∧
        ∃ e, surcharge t.scheme = some e ∧ total (dataIntent chain payload) t e ≤ t.limit ∧
          expected (dataIntent chain payload) t e = r) ∧
      (reconstructed o ∧ dataFields c ∧ n = m) ∧
      (copy = none ∨ copy = some ⟨none,none⟩) := by
  rw [fileAccepted,accepted fits,dataRebuilt]

theorem streamAndPayment (q : Quote) (o : OpenChecks) (c : DataChecks) (n : FileNote)
    (read : Nat → Result Unit (Option Bytes)) (r : Request) :
    fromReader q (recoveredData o c n) read = .ok r ↔
    q = .ok r ∧ reconstructed o ∧ dataFields c ∧ read n.len = .ok (some n.fingerprint) := by
  simp only [readerAccepted,dataRebuilt]
  constructor
  · rintro ⟨ok,m,⟨recov,fields,rfl⟩,same⟩
    exact ⟨ok,recov,fields,same⟩
  · rintro ⟨ok,recov,fields,same⟩
    exact ⟨ok,n,⟨recov,fields,rfl⟩,same⟩

#print axioms coinRebuilt
#print axioms dataRebuilt
#print axioms publicCoin
#print axioms fileAndPayment
#print axioms streamAndPayment
#print axioms approved
#print axioms intentFirst
#print axioms coinAmount
#print axioms dataAmount
#print axioms separatePayments
#print axioms fundingFirst
#print axioms backupFirst
#print axioms lengthBeforeCopy
#print axioms parseBeforeFingerprint
#print axioms fingerprintBeforeOpen
#print axioms openFailure
#print axioms fileAccepted
#print axioms readerAccepted
#print axioms readerFailure
#print axioms readerShort
#print axioms checkedData

end Ghost.Funding
