import ExtractedRust
import RustBuilderProofs
import EvaluatorBridge
import ExtractedGo
import GoCoreProofs
import ObservedCases

/-!
# Kernel-Checked Live Differential Proofs

Every theorem below is checked by the Lean 4 kernel (`by decide`, zero
`native_decide`) against `ObservedCases.lean`, which `project.py` captures from
live execution of the compiled production Rust (`ghost-proofs` + Plonky3) and
Go (`ghost-node`) codebases.
-/

namespace Ghost.CodeProofs.Differential

open Ghost.CodeProofs.Rust
open Ghost.CodeProofs.Evaluator
open Ghost.CodeProofs.Go
open Ghost.CodeProofs.Observed

/-! ## Helpers for Concrete Differential Test Vectors -/

private def mkWord (len : Nat) (idx : Option Nat) (val : Nat) : List Nat :=
  (List.range len).map fun i =>
    match idx with
    | some k => if i == k then val else 0
    | none => 0

private def u128ToWord32 (v : Nat) : List Nat :=
  (List.range 32).map fun i =>
    if i < 16 then 0
    else (v / 2^(8 * (31 - i))) % 256

private def bbOfNat (n : Nat) : BB := BB.ofNat n

private def efOfList (xs : List Nat) : EF8 :=
  ⟨fun i => bbOfNat (xs.getD i.val 0)⟩

private def efToList (x : EF8) : List Nat :=
  [ (x.c 0).val, (x.c 1).val, (x.c 2).val, (x.c 3).val,
    (x.c 4).val, (x.c 5).val, (x.c 6).val, (x.c 7).val ]

private def exceptEq [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .error e1, .error e2 => e1 == e2
  | .ok a1, .ok a2 => a1 == a2
  | _, _ => false

private def testA : EF8 := efOfList [3, 7, 11, 13, 17, 19, 23, 29]
private def testB : EF8 := efOfList [5, 2, 1, 9, 4, 6, 8, 10]

/-! ## 1. Live Rust & Plonky3 Differential Proofs -/

/-- Live Rust `amount_is_valid` agrees with AST-extracted `Rust.amount_is_valid`
    on every boundary case. -/
theorem diff_rust_amount_valid :
    obsRustAmount.all (fun (idx, ok) =>
      Rust.amount_is_valid (mkWord 32 idx 9) == ok) = true := by
  decide

/-- Live Rust `limb` agrees with AST-extracted `Rust.limb` across all 4 limbs
    of the 96-bit test amounts. -/
theorem diff_rust_limbs :
    let vW := u128ToWord32 1000000000000000000
    let vpW := u128ToWord32 350000000000000000
    let outW := u128ToWord32 600000000000000000
    let feeW := u128ToWord32 50000000000000000
    obsRustLimbs.all (fun (l, lv, lvp, lout, lfee) =>
      (Rust.limb vW l == lv) &&
      (Rust.limb vpW l == lvp) &&
      (Rust.limb outW l == lout) &&
      (Rust.limb feeW l == lfee)) = true := by
  decide

/-- Live Rust `conservation_carries` agrees with AST-extracted
    `Rust.conservation_carries`. -/
theorem diff_rust_carries :
    let vW := u128ToWord32 1000000000000000000
    let vpW := u128ToWord32 350000000000000000
    let outW := u128ToWord32 600000000000000000
    let feeW := u128ToWord32 50000000000000000
    Rust.conservation_carries vW outW vpW feeW = some obsRustCarries := by
  decide

/-- Live Rust `coin_reveal_v2_public_values` layout summary (total length 655
    and byte probes at every field boundary) agrees with AST-extracted
    `Rust.coin_reveal_v2_public_values`. -/
theorem diff_rust_reveal_v2_public_values :
    let params : ChainParams := {
      chain_id := [1, 2, 3, 4, 5, 6, 7, 8],
      version := [9, 10],
      domain := List.replicate 32 0x11
    }
    let tx : CoinRevealV2 := {
      root := List.replicate 32 0x22,
      marker := List.replicate 32 0x33,
      remainder := List.replicate 32 0x44,
      recipient := List.replicate 20 0x55,
      out := u128ToWord32 600000000000000000,
      fee := u128ToWord32 50000000000000000,
      remainder_note := List.replicate NOTE_V3_BYTES 0x66,
      remainder_tag := List.replicate REMAINDER_TAG_BYTES 0x77
    }
    (match Rust.coin_reveal_v2_public_values (fun _ => obsRustRevealV2Digest) params tx with
    | none => false
    | some pub =>
      (pub.length == 655) &&
      (obsRustRevealV2Digest.length == 32) &&
      (pub.drop 623 == obsRustRevealV2Digest) &&
      ([ pub.length,
        pub.getD 0 0, pub.getD 8 0, pub.getD 42 0, pub.getD 47 0,
        pub.getD 143 0, pub.getD 163 0, pub.getD 195 0, pub.getD 227 0,
        pub.getD 607 0, pub.getD 622 0 ] == obsRustRevealV2Summary)) = true := by
  decide

/-- Live Plonky3 `BabyBear::from_u8` internal Montgomery `u32` representation
    and canonical `u32` value agree with `Rust.bb_from_u8` and `Rust.montyReduce`. -/
theorem diff_rust_bb_from_u8 :
    obsRustBBFromU8.all (fun (b, rawMonty, canon) =>
      (Rust.bb_from_u8 b == rawMonty) &&
      (Rust.montyReduce rawMonty == canon)) = true := by
  decide

/-- Live Rust `bounded::decode_exact` / `decode_zero_padded` decisions agree
    with AST-extracted `STARK_PROOF_BUDGET` guards. -/
theorem diff_rust_bounded_guards :
    let st := BudgetState.new STARK_PROOF_BUDGET
    let goodOk := (BudgetState.charge_seq st (some 4)).isSome
    let overLenOk := (BudgetState.charge_seq st (some 20000)).isSome
    let perSeqOk := decide (9000 ≤ STARK_PROOF_BUDGET.max_seq_len)
    let floodOk := decide (1 + 4 + 4 * 9000 ≤ STARK_PROOF_BUDGET.max_seqs)
    perSeqOk = true ∧ (goodOk, overLenOk, floodOk) = obsRustBounded := by
  decide

/-- Live Plonky3 `BinomialExtensionField<BabyBear, 8>` multiplication agrees
    coordinate-for-coordinate with `EvaluatorBridge.EF8.mulFast` (hence `EF8.mul`). -/
theorem diff_plonky3_ef8_mul :
    efToList (EF8.mulFast testA testB) = obsRustEF8Mul := by
  decide

/-- Every field inverse emitted by Plonky3 for the 4-point coset test is verified
    by the Lean kernel to satisfy `x * inv = 1` in `EF8`, and the coset generator
    has exact order 4. -/
theorem diff_plonky3_interp_inverses_valid :
    let g := bbOfNat obsInterpShift
    let h := bbOfNat obsInterpGen
    let invN := efOfList obsInterpInvN
    let invNGN := efOfList obsInterpInvNGN
    let invZ := efOfList obsInterpInvZ
    let g4 := g ^ 4
    let pts := [g, g * h, g * (h ^ 2), g * (h ^ 3)]
    (h ^ 4 == 1) &&
    (efToList (EF8.mulFast (EF8.embed (bbOfNat 4)) invN) == efToList 1) &&
    (efToList (EF8.mulFast (EF8.embed (bbOfNat 4 * g4)) invNGN) == efToList 1) &&
    (efToList (EF8.mulFast testA invZ) == efToList 1) &&
    ((obsInterpDiffs.zip pts).all fun ((xi, invDL), pt) =>
      (xi == pt.val) &&
      (efToList (EF8.mulFast (testA - EF8.embed pt) (efOfList invDL)) == efToList 1)) = true := by
  decide

/-- Live Plonky3 `RowMajorMatrix::interpolate_coset` agrees coordinate-for-coordinate
    with `EvaluatorBridge.evalCosetThreeBranch` across ALL THREE branches:
    on-domain (`g * h^2`), zero-point (`z = 0`), and off-domain nonzero (`z = testA`). -/
theorem diff_plonky3_periodic_three_branches :
    let g := bbOfNat obsInterpShift
    let invN := efOfList obsInterpInvN
    let invNGN := efOfList obsInterpInvNGN
    let invZ := efOfList obsInterpInvZ
    let vals : List BB := [bbOfNat 11, bbOfNat 23, bbOfNat 37, bbOfNat 53]
    let items : List (BB × BB × EF8) :=
      (obsInterpDiffs.zip vals).map fun ((xi, invDL), vi) => (bbOfNat xi, vi, efOfList invDL)
    let x2 := bbOfNat ((obsInterpDiffs.getD 2 (0, [])).1)
    let rOn := evalCosetThreeBranch (EF8.embed x2) 4 g invN invNGN invZ items
    let rZero := evalCosetThreeBranch 0 4 g invN invNGN 0 items
    let rAdj := evalCosetThreeBranch testA 4 g invN invNGN invZ items
    (efToList rOn == obsInterpOnDomain) &&
    (efToList rZero == obsInterpZero) &&
    (efToList rAdj == obsInterpAdjusted) = true := by
  decide

/-- Live Plonky3 `VerifierConstraintFolder<Config>` ordered constraint folding
    agrees coordinate-for-coordinate with both `EvaluatorBridge.runVerifierFolder` and
    `EvaluatorBridge.hornerSum` across `mainLocal`, `mainNext`,
    `periodic`, `publicVal`, and all three row selectors. -/
theorem diff_plonky3_verifier_folder :
    let localRow := [testA, testB]
    let nextRow := [testA + testB, EF8.mulFast testA testB]
    let periodic := [efOfList [41, 0, 0, 0, 0, 0, 0, 0]]
    let pubVals := [bbOfNat 101, bbOfNat 202]
    let env : OodEnv := {
      localRow := fun i => localRow.getD i 0,
      nextRow := fun i => nextRow.getD i 0,
      periodicVals := fun i => periodic.getD i 0,
      publicVals := fun i => pubVals.getD i 0,
      isFirstRow := efOfList [2, 1, 0, 0, 0, 0, 0, 0],
      isLastRow := efOfList [0, 3, 1, 0, 0, 0, 0, 0],
      isTransition := efOfList [1, 0, 2, 0, 0, 0, 0, 0]
    }
    let alpha := efOfList [5, 3, 1, 0, 0, 0, 0, 0]
    let cs : List GatedConstraint := [
      { sel := .isFirstRow, expr := .sub (.mainLocal 0) (.publicVal 0) },
      { sel := .isTransition, expr := .sub (.mainNext 0) (.add (.mainLocal 0) (.mainLocal 1)) },
      { sel := .isLastRow, expr := .sub (.mul (.mainLocal 1) (.periodic 0)) (.publicVal 1) }
    ]
    (efToList (runVerifierFolder env alpha cs) == obsRustFolderAcc) &&
    (efToList (hornerSum alpha (cs.map (evalGated env))) == obsRustFolderAcc) = true := by
  decide

/-! ## 2. Live Go (`ghost-node`) Differential Proofs -/

/-- Live Go `Params.BlockReward` agrees with AST-extracted `go_BlockReward`
    across all 24 sampled heights in `Launch30s` and `Launch60s`. -/
theorem diff_go_block_reward :
    obsGoRewards.all (fun (p, h, rew) => go_BlockReward p h == rew) = true := by
  decide

/-- Live Go `Params.CheckTimestamp` agrees with AST-extracted `go_CheckTimestamp`
    across all 12 boundary cases covering all 4 return values. -/
theorem diff_go_check_timestamp :
    obsGoTimestamps.all (fun (parent, blk, now, res) =>
      go_CheckTimestamp Launch30s parent blk now == res) = true := by
  decide

/-- Live Go `WindowStart` agrees with AST-extracted `go_WindowStart`. -/
theorem diff_go_window_start :
    obsGoWindowStarts.all (fun (h, ws) => go_WindowStart h == ws) = true := by
  decide

/-- Live Go `WindowFeeGas` agrees with AST-extracted `go_WindowFeeGas`. -/
theorem diff_go_window_fee_gas :
    obsGoWindowFees.all (fun (bRef, gas, res) => exceptEq (go_WindowFeeGas bRef gas) res) = true := by
  decide

/-- Live Go `Fee.CoverGas` agrees with AST-extracted `go_CoverGas` across
    nominal, elevated-burn, short-fee refusal, and negative-base-fee cases. -/
theorem diff_go_cover_gas :
    obsGoCoverGas.all (fun (price, total, beta, gas, expected) =>
      let f : GoFee := { price := price, basePart := 0, burn := 0, tip := 0, total := total }
      let got := match go_CoverGas f beta gas with
        | .error e => Except.error e
        | .ok out => Except.ok (out.burn, out.tip)
      exceptEq got expected) = true := by
  decide

/-- Live Go `DecodeReveal` agrees with AST-extracted `go_DecodeRevealDispatch`
    across v2, v1, wrong type, wrong length, wrong version, and zero remainder tag. -/
theorem diff_go_decode_reveal :
    obsGoDecodeReveal.all (fun (txType, envLen, ver, tagZero, expected) =>
      exceptEq (go_DecodeRevealDispatch txType envLen ver tagZero) expected) = true := by
  decide

/-- Live Go `readAmount` agrees with AST-extracted `go_readAmount_ok`. -/
theorem diff_go_read_amount :
    obsGoReadAmount.all (fun (len, idx, ok) =>
      go_readAmount_ok (mkWord len idx 7) == ok) = true := by
  decide

/-- Live Go `EscrowSlot` transitions (`take`, `closeIfEmpty`, `close`, `Balanced`)
    agree with AST-extracted `applyEscrowOp` and `go_EscrowSlot_Balanced` across
    all 11 open, pay, recommit, debit, close, underflow, nonce-max, and closed cases. -/
theorem diff_go_escrow_transitions :
    obsGoEscrow.all (fun (before, op, expected) =>
      let got := match applyEscrowOp before op with
        | .error e => Except.error e
        | .ok after => Except.ok (after, go_EscrowSlot_Balanced after)
      exceptEq got expected) = true := by
  decide

end Ghost.CodeProofs.Differential

#print axioms Ghost.CodeProofs.Differential.diff_rust_amount_valid
#print axioms Ghost.CodeProofs.Differential.diff_rust_limbs
#print axioms Ghost.CodeProofs.Differential.diff_rust_carries
#print axioms Ghost.CodeProofs.Differential.diff_rust_reveal_v2_public_values
#print axioms Ghost.CodeProofs.Differential.diff_rust_bb_from_u8
#print axioms Ghost.CodeProofs.Differential.diff_rust_bounded_guards
#print axioms Ghost.CodeProofs.Differential.diff_plonky3_ef8_mul
#print axioms Ghost.CodeProofs.Differential.diff_plonky3_interp_inverses_valid
#print axioms Ghost.CodeProofs.Differential.diff_plonky3_periodic_three_branches
#print axioms Ghost.CodeProofs.Differential.diff_plonky3_verifier_folder
#print axioms Ghost.CodeProofs.Differential.diff_go_block_reward
#print axioms Ghost.CodeProofs.Differential.diff_go_check_timestamp
#print axioms Ghost.CodeProofs.Differential.diff_go_window_start
#print axioms Ghost.CodeProofs.Differential.diff_go_window_fee_gas
#print axioms Ghost.CodeProofs.Differential.diff_go_cover_gas
#print axioms Ghost.CodeProofs.Differential.diff_go_decode_reveal
#print axioms Ghost.CodeProofs.Differential.diff_go_read_amount
#print axioms Ghost.CodeProofs.Differential.diff_go_escrow_transitions
