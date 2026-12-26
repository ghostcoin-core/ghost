import FundingDecision

namespace Ghost.Funding

def domain (r : Request) : Domain := ⟨r.tx.chain,r.terms.genesis⟩
def intended (r : Request) (hash : Bytes) : Signed :=
  ⟨r.tx,r.terms.scheme,r.terms.sender,hash⟩

theorem compareExact (r : Request) (answer : Decoded) (hash : Bytes) :
    compareSigned r answer = .ok hash ↔ answer = .ok (intended r hash) := by
  cases answer with
  | error e => simp [compareSigned]
  | ok s => cases s; simp [compareSigned,intended]; grind

theorem mismatch (r : Request) (s : Signed) :
    compareSigned r (.ok s) = .error .mismatch ↔
      s.sender ≠ r.terms.sender ∨ s.scheme ≠ r.terms.scheme ∨ s.tx ≠ r.tx := by
  simp [compareSigned]; grind

theorem noCall (r : Request) (bytes : Bytes) (read : Verifier) :
    (verify r bytes read).called = none ↔ bytes.length > maxEnvelope := by
  unfold verify dispatch
  split <;> simp_all

theorem tooLong (r : Request) (bytes : Bytes) (read : Verifier) (over : maxEnvelope < bytes.length) :
    verify r bytes read = ⟨none,.error (.envelope .length)⟩ := by
  simp [verify,dispatch,over]

theorem calledExactly (r : Request) (bytes : Bytes) (read : Verifier)
    (fits : bytes.length ≤ maxEnvelope) :
    verify r bytes read = ⟨some (domain r),compareSigned r (read bytes (domain r))⟩ := by
  simp [verify,dispatch,Nat.not_lt.mpr fits,domain]

theorem propagates (r : Request) (bytes : Bytes) (read : Verifier) (why : EnvelopeError)
    (fits : bytes.length ≤ maxEnvelope) (error : read bytes (domain r) = .error why) :
    verify r bytes read = ⟨some (domain r),.error (.envelope why)⟩ := by
  rw [calledExactly r bytes read fits,error]
  rfl

theorem verified (r : Request) (bytes : Bytes) (read : Verifier) (hash : Bytes) :
    (verify r bytes read).result = .ok hash ↔
    bytes.length ≤ maxEnvelope ∧ read bytes (domain r) = .ok (intended r hash) := by
  by_cases fits : bytes.length ≤ maxEnvelope
  · rw [calledExactly r bytes read fits]
    simp [compareExact,fits]
  · rw [tooLong r bytes read (Nat.lt_of_not_ge fits)]
    simp [fits]

theorem payment (i : Intent) (t : Terms) (r : Request) (bytes : Bytes) (read : Verifier)
    (hash : Bytes) (fits : t.fits) :
    (quote i t = .ok r ∧ (verify r bytes read).result = .ok hash) ↔
    ready i t ∧ bytes.length ≤ maxEnvelope ∧
      ∃ e, surcharge t.scheme = some e ∧ total i t e ≤ t.limit ∧ expected i t e = r ∧
        read bytes ⟨t.chain,t.genesis⟩ = .ok
          ⟨⟨i.chain,t.nonce,t.tip,t.fee,units i e,some i.entry,i.value,i.payload,[]⟩,t.scheme,t.sender,hash⟩ := by
  rw [verified,accepted fits]
  constructor
  · rintro ⟨⟨pass,e,s,lim,rfl⟩,width,answer⟩
    refine ⟨pass,width,e,s,lim,rfl,?_⟩
    rw [pass.1.1]
    exact answer
  · rintro ⟨pass,width,e,s,lim,rfl,answer⟩
    refine ⟨⟨pass,e,s,lim,rfl⟩,width,?_⟩
    rw [pass.1.1] at answer
    exact answer

/-- Two approvals on the same domain cannot both accept these same bytes
    through the same deterministic verifier for different signed fields. -/
theorem oneSignedIntent {r a : Request} {bytes h k : Bytes} {read : Verifier}
    (same : domain r = domain a) (x : (verify r bytes read).result = .ok h)
    (y : (verify a bytes read).result = .ok k) :
    r.tx = a.tx ∧ r.terms.sender = a.terms.sender ∧ r.terms.scheme = a.terms.scheme ∧ h = k := by
  obtain ⟨_,rx⟩ := (verified _ _ _ _).mp x
  obtain ⟨_,ay⟩ := (verified _ _ _ _).mp y
  rw [same,ay] at rx
  simp [intended] at rx
  exact ⟨rx.1.symm,rx.2.2.1.symm,rx.2.1.symm,rx.2.2.2.symm⟩

theorem endianLength (width n : Nat) : (bigEndian width n).length = width := by
  simp [bigEndian]

theorem trimmedLength (width n : Nat) : (trimmed width n).length ≤ width := by
  unfold trimmed
  exact Nat.le_trans (List.dropWhile_sublist _).length_le (Nat.le_of_eq (endianLength _ _))

theorem headerBound (n : Nat) : headerSize n ≤ 9 := by
  have h := trimmedLength 8 n
  unfold headerSize
  split <;> omega

theorem stringBound (b : Bytes) : stringSize b ≤ b.length + 9 := by
  have h := headerBound b.length
  unfold stringSize
  split <;> omega

theorem shortString (b : Bytes) (short : b.length < 56) : stringSize b ≤ b.length + 1 := by
  unfold stringSize headerSize
  simp only [if_pos short]
  split <;> omega

theorem integerBound (n : Nat) : uintSize n ≤ 17 := by
  have h := trimmedLength 16 n
  have h' := shortString (trimmed 16 n) (by omega)
  unfold uintSize
  omega

/-- Conservative bound using 16 bytes per integer and up to nine bytes
    per long RLP header. This function assumes the access list is empty. -/
theorem frameBound {tx : Tx} {scheme : Nat} {key sig : Bytes}
    (toWidth : (tx.destination.getD []).length = 20)
    (width : tx.payload.length = payloadWidth)
    (wire : wireWidths scheme = some (key.length,sig.length)) :
    frameSize tx scheme key sig ≤ 9810 := by
  obtain ⟨_,hk,hs⟩ := wireSupported _ _ _ wire
  have := integerBound tx.chain
  have := integerBound tx.nonce
  have := integerBound tx.tip
  have := integerBound tx.fee
  have := integerBound tx.gas
  have := integerBound tx.value
  have := shortString (tx.destination.getD []) (by omega)
  have := stringBound tx.payload
  have := endianLength 2 scheme
  have := shortString (bigEndian 2 scheme) (by omega)
  have := stringBound key
  have := stringBound sig
  have hz : headerSize 0 = 1 := by decide
  unfold payloadWidth at width
  unfold frameSize encodedSize
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (headerBound _) 1) _) (by omega)

theorem canonicalFits {i : Intent} {t : Terms} {r : Request} {key sig : Bytes}
    (fits : t.fits) (ok : quote i t = .ok r)
    (addr : i.entry.length = 20) (payload : i.payload.length = payloadWidth)
    (sizes : wireWidths t.scheme = some (key.length,sig.length)) :
    r.tx.access = [] ∧ frameSize r.tx t.scheme key sig + 92 ≤ maxEnvelope := by
  obtain ⟨_,_,_,_,_,_,dest,_,data,access,_⟩ := exactFields fits ok
  have h := frameBound (tx := r.tx) (by rw [dest]; exact addr) (by rw [data]; exact payload) sizes
  unfold maxEnvelope
  exact ⟨access,by omega⟩

theorem canonicalRead {i : Intent} {t : Terms} {r : Request} {key sig bytes : Bytes}
    (fits : t.fits) (ok : quote i t = .ok r)
    (addr : i.entry.length = 20) (payload : i.payload.length = payloadWidth)
    (sizes : wireWidths t.scheme = some (key.length,sig.length))
    (encoded : bytes.length = frameSize r.tx t.scheme key sig) (read : Verifier) :
    (verify r bytes read).called = some (domain r) := by
  have := (canonicalFits fits ok addr payload sizes).2
  rw [calledExactly r bytes read (by omega)]

#print axioms compareExact
#print axioms mismatch
#print axioms noCall
#print axioms tooLong
#print axioms calledExactly
#print axioms propagates
#print axioms verified
#print axioms payment
#print axioms oneSignedIntent
#print axioms endianLength
#print axioms trimmedLength
#print axioms headerBound
#print axioms stringBound
#print axioms shortString
#print axioms integerBound
#print axioms frameBound
#print axioms canonicalFits
#print axioms canonicalRead

end Ghost.Funding
