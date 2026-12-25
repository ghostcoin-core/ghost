/- Mechanically generated from production Rust ASTs by extract_rust.rs.
   Do not edit by hand; regenerate via project.py. -/

namespace Ghost.CodeProofs.Rust

def U64_MAX : Nat := 2^64 - 1
def BABYBEAR_PRIME : Nat := 2013265921
def BABYBEAR_MONTY_BITS : Nat := 32
def BABYBEAR_MONTY_MU : Nat := 2281701377

def bb_from_u8 (b : Nat) : Nat :=
  ((b <<< BABYBEAR_MONTY_BITS) % BABYBEAR_PRIME)

def checkedSubNat (a b : Nat) : Option Nat :=
  if a < b then none else some (a - b)

def checkedAddU64 (a b : Nat) : Option Nat :=
  if a + b <= U64_MAX then some (a + b) else none

def satAddU64 (a b : Nat) : Nat :=
  Nat.min (a + b) U64_MAX

def writeSlice (dst : List Nat) (offset : Nat) (src : List Nat) : List Nat :=
  dst.take offset ++ src ++ dst.drop (offset + src.length)

structure ChainParams where
  chain_id : List Nat
  version : List Nat
  domain : List Nat
  deriving Repr, DecidableEq

structure LayoutField where
  name : String
  offset : Nat
  width : Nat
  deriving Repr, DecidableEq

structure FieldWriter where
  layout : List LayoutField
  bytes : List Nat
  written : List Bool
  deriving Repr, DecidableEq

structure CoinRevealV2 where
  root : List Nat
  marker : List Nat
  remainder : List Nat
  remainder_note : List Nat
  recipient : List Nat
  out : List Nat
  fee : List Nat
  remainder_tag : List Nat
  deriving Repr, DecidableEq

inductive ProofError where
  | amountOutOfRange
  | zeroRemainderTag
  | rejected
  deriving Repr, DecidableEq

structure DeserializeBudget where
  max_seqs : Nat
  max_seq_len : Nat
  max_elems : Nat
  max_depth : Nat
  deriving Repr, DecidableEq

structure BudgetState where
  remaining_seqs : Nat
  max_seq_len : Nat
  remaining_elems : Nat
  depth : Nat
  max_depth : Nat
  deriving Repr, DecidableEq

structure HeaderChainParams where
  block_time : Nat
  half_life : Nat
  start_difficulty : Nat
  min_difficulty : Nat
  future_drift : Nat
  deriving Repr, DecidableEq

inductive HeaderGuardError where
  | number
  | timestampNotAfterParent
  | timestampOutOfRange
  | tooFarAhead
  deriving Repr, DecidableEq

-- From proofs/src/hash.rs
def COIN_V2 : List Nat := [2, 1]
def POLICY_ADDRESS_BYTES : Nat := 20

-- From proofs/src/amount.rs
def AMOUNT_LIMBS : Nat := 6
def AMOUNT_HIGH_BYTES : Nat := 20
def V_MAX : Nat := (((1 <<< 96)) - 1)
def CARRIES : Nat := (AMOUNT_LIMBS - 1)

def amount_is_valid (word : List Nat) : Bool :=
  ((word.take AMOUNT_HIGH_BYTES).all (fun byte => (byte == 0)))

def amount_limbs (word : List Nat) : List Nat :=
  ((List.range AMOUNT_LIMBS).map (fun k => (((word.getD (AMOUNT_HIGH_BYTES + (2 * k)) 0) <<< 8) ||| (word.getD ((AMOUNT_HIGH_BYTES + (2 * k)) + 1) 0))))

def limb (word : List Nat) (j : Nat) : Nat :=
  ((amount_limbs word).getD ((AMOUNT_LIMBS - 1) - j) 0)

def limb_bytes (j : Nat) : Nat × Nat :=
  ((30 - (2 * j)), (31 - (2 * j)))

def conservation_carries (v out remainder fee : List Nat) : Option (List Nat) := do
  if (!([v, out, remainder, fee].all amount_is_valid)) then
    none
  else
    let carries := (List.replicate CARRIES 0)
    let carry := 0
    let (carries, carry) ← (List.range AMOUNT_LIMBS).foldlM (fun (carries, carry) j => do
      let left := ((((limb out j) + (limb remainder j)) + (limb fee j)) + carry)
      let diff ← (checkedSubNat left (limb v j))
      if ((diff % ((1 <<< 16))) != 0) then
        none
      else
        let carry := (diff >>> 16)
        if (carry > 2) then
          none
        else
          let carries := if ((j + 1) < AMOUNT_LIMBS) then carries.set j carry else carries
          some (carries, carry)) (carries, carry)
    (if ((carry == 0)) then some carries else none)

def conservation_holds (v out remainder fee : List Nat) : Bool :=
  (conservation_carries v out remainder fee).isSome

-- From proofs/src/reveal_v2.rs (note width)
def NOTE_V3_BYTES : Nat := 380

-- From proofs/src/binding.rs
def PROTOCOL_VERSION_1 : List Nat := [0, 1]
def PROTOCOL_VERSION_2 : List Nat := [0, 2]
def STATEMENT_COIN_REVEAL : Nat := 1
def STATEMENT_VERSION_1 : Nat := 1
def STATEMENT_VERSION_2 : Nat := 2
def PURPOSE_SPEND : Nat := 1
def REMAINDER_TAG_BYTES : Nat := 16

def COIN_REVEAL_V2_LAYOUT : List LayoutField :=
  [{ name := "chain_id", offset := 0, width := 8 }, { name := "version", offset := 8, width := 2 }, { name := "domain", offset := 10, width := 32 }, { name := "statement", offset := 42, width := 1 }, { name := "statement_version", offset := 43, width := 1 }, { name := "type", offset := 44, width := 2 }, { name := "purpose", offset := 46, width := 1 }, { name := "root", offset := 47, width := 32 }, { name := "marker", offset := 79, width := 32 }, { name := "remainder", offset := 111, width := 32 }, { name := "recipient", offset := 143, width := 20 }, { name := "out", offset := 163, width := 32 }, { name := "fee", offset := 195, width := 32 }, { name := "remainder_note", offset := 227, width := NOTE_V3_BYTES }, { name := "remainder_tag", offset := (227 + NOTE_V3_BYTES), width := REMAINDER_TAG_BYTES }]

def fields_len (layout : List LayoutField) : Nat :=
  match layout.getLast? with
  | some last => (last.offset + last.width)
  | none => 0

def FieldWriter.put (w : FieldWriter) (name : String) (value : List Nat) : Option FieldWriter :=
  match w.layout.findIdx? (fun f => f.name == name) with
  | none => none
  | some index =>
    match w.layout[index]? with
    | none => none
    | some f =>
      if value.length != f.width then none
      else if w.written.getD index false then none
      else
        some {
          layout := w.layout,
          bytes := writeSlice w.bytes f.offset value,
          written := w.written.set index true
        }

def FieldWriter.finish (w : FieldWriter) : Option (List Nat) :=
  if w.written.all id then some w.bytes else none

def FieldWriter.untyped (layout : List LayoutField) (params : ChainParams)
    (statement statement_version purpose : Nat) : Option FieldWriter :=
  let w : Option FieldWriter := some {
    layout := layout,
    bytes := List.replicate (fields_len layout) 0,
    written := List.replicate layout.length false
  }
  let w := w >>= fun s => FieldWriter.put s "chain_id" params.chain_id
  let w := w >>= fun s => FieldWriter.put s "version" params.version
  let w := w >>= fun s => FieldWriter.put s "domain" params.domain
  let w := w >>= fun s => FieldWriter.put s "statement" [statement]
  let w := w >>= fun s => FieldWriter.put s "statement_version" [statement_version]
  let w := w >>= fun s => FieldWriter.put s "purpose" [purpose]
  w

def FieldWriter.with_version (binding : List LayoutField) (params : ChainParams)
    (statement statement_version : Nat) (type_tag : List Nat) (purpose : Nat) : Option FieldWriter :=
  (FieldWriter.untyped binding params statement statement_version purpose) >>= fun s => FieldWriter.put s "type" type_tag

-- From proofs/src/reveal_v2.rs
def coin_reveal_v2_fields (params : ChainParams) (tx : CoinRevealV2) : Option (List Nat) :=
  ((((((((((FieldWriter.with_version COIN_REVEAL_V2_LAYOUT params STATEMENT_COIN_REVEAL STATEMENT_VERSION_2 COIN_V2 PURPOSE_SPEND) >>= fun w => FieldWriter.put w "root" tx.root) >>= fun w => FieldWriter.put w "marker" tx.marker) >>= fun w => FieldWriter.put w "remainder" tx.remainder) >>= fun w => FieldWriter.put w "recipient" tx.recipient) >>= fun w => FieldWriter.put w "out" tx.out) >>= fun w => FieldWriter.put w "fee" tx.fee) >>= fun w => FieldWriter.put w "remainder_note" tx.remainder_note) >>= fun w => FieldWriter.put w "remainder_tag" tx.remainder_tag) >>= FieldWriter.finish)

def coin_reveal_v2_public_values (digestFn : List Nat → List Nat)
    (params : ChainParams) (tx : CoinRevealV2) : Option (List Nat) := do
  let pubBytes ← (coin_reveal_v2_fields params tx)
  let binding := (digestFn pubBytes)
  some (pubBytes ++ binding)

def verify_coin_reveal_v2 (digestFn : List Nat → List Nat)
    (starkVerify : Option (List Nat) → List Nat → Except ProofError Unit)
    (params : ChainParams) (tx : CoinRevealV2) (proof : List Nat) : Except ProofError Unit :=
  if ((!(amount_is_valid tx.out)) || (!(amount_is_valid tx.fee))) then Except.error ProofError.amountOutOfRange
  else if (tx.remainder_tag == (List.replicate REMAINDER_TAG_BYTES 0)) then Except.error ProofError.zeroRemainderTag
  else (starkVerify (coin_reveal_v2_public_values digestFn params tx) proof)

-- From proofs/src/stark.rs
def public_field (pubBytes : List Nat) : List Nat :=
  (pubBytes.map (fun b => (bb_from_u8 b)))

-- From proofs/src/bounded.rs
def STARK_PROOF_BUDGET : DeserializeBudget :=
  { max_seqs := 32768, max_seq_len := 16384, max_elems := 1500000, max_depth := 24 }

def LAYER_PROOF_BUDGET : DeserializeBudget :=
  { max_seqs := 65536, max_seq_len := 16384, max_elems := 2000000, max_depth := 24 }

def BudgetState.new (b : DeserializeBudget) : BudgetState :=
  { remaining_seqs := b.max_seqs, max_seq_len := b.max_seq_len, remaining_elems := b.max_elems, depth := 0, max_depth := b.max_depth }

def BudgetState.enter (st : BudgetState) : Option BudgetState :=
  if (st.depth >= st.max_depth) then none
  else some { st with depth := (st.depth + 1) }

def BudgetState.leave (st : BudgetState) : BudgetState :=
  { st with depth := (st.depth - 1) }

def BudgetState.charge_seq (st : BudgetState) (hint : Option Nat) : Option BudgetState :=
  if (st.remaining_seqs == 0) then none
  else
    let st := { st with remaining_seqs := (st.remaining_seqs - 1) }
    match hint with
    | some len => if ((len > st.max_seq_len) || (len > st.remaining_elems)) then none else some st
    | none => some st

def BudgetState.charge_elem (st : BudgetState) (seq_count : Nat) : Option (BudgetState × Nat) :=
  if ((seq_count >= st.max_seq_len) || (st.remaining_elems == 0)) then none
  else some ({ st with remaining_elems := (st.remaining_elems - 1) }, (seq_count + 1))

def GuardSeq.capped_size_hint (st : BudgetState) (hint : Nat) : Nat :=
  (Nat.min (Nat.min hint st.max_seq_len) st.remaining_elems)

-- From client/src/header_chain.rs
def TIMESTAMP_LIMIT : Nat := (1 <<< 63)

def HEADER_PARAMS_THIRTY_SECONDS : HeaderChainParams :=
  { block_time := 30, half_life := 3600, start_difficulty := (1 <<< 24), min_difficulty := (1 <<< 17), future_drift := 30 }

def HEADER_PARAMS_SIXTY_SECONDS : HeaderChainParams :=
  { block_time := 60, half_life := 3600, start_difficulty := (1 <<< 25), min_difficulty := (1 <<< 17), future_drift := 30 }

def HeaderChainParams.is_valid (p : HeaderChainParams) : Bool :=
  ((((p.block_time > 0) && (p.half_life > 0)) && (p.start_difficulty > 0)) && (p.min_difficulty > 0))

def header_extension_and_time_guard
    (future_drift parent_number parent_time height block_time now : Nat) :
    Except HeaderGuardError Unit :=
  if ((checkedAddU64 parent_number 1) != (some height)) then Except.error HeaderGuardError.number
  else if (block_time <= parent_time) then Except.error HeaderGuardError.timestampNotAfterParent
  else if (block_time >= TIMESTAMP_LIMIT) then Except.error HeaderGuardError.timestampOutOfRange
  else if (block_time > (satAddU64 now future_drift)) then Except.error HeaderGuardError.tooFarAhead
  else Except.ok ()

end Ghost.CodeProofs.Rust
