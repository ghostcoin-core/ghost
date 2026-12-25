"""Kernel checks for the transaction type gate, account schemes and precompiles."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "TxGateLayout TypeGate Schemes Precompiles TxGateRows TxGateCases"
).split()
REQUIRED = {"Ghost.TxGate." + name for name in (
    "typeGateLayout admittedIff admittedRange admitIffCheckOk secp256k1Refused "
    "legacyTypesRefused directRevealRefused outsideRangeRefused allNonGhostRefused "
    "distinctNamedTxTypes senderOnlyAccountTx noSecp256k1Sender processorOnlyAdmitted "
    "schemeLayout schemeSizesIff schemeSizesBijection schemeSizesInjective "
    "rescuePubKeyPartition verifyGasAligned bindingCheaperThanAccount rescueNormalize "
    "canonicalIdempotent rescueSameIdentity distinctCanonicalAddresses "
    "sunsetUnsetAdmitsAllFour sunsetRefusesMLDSARescue sunsetAdmitsSLHDSARescue "
    "sunsetAdmitsBaseSchemes beforeSunsetMatchesUnset sunsetMonotone "
    "sigHashDomainSeparated revealV1V2Geometry revealV1V2Disjoint "
    "revealV2RequiresNonZeroTag revealGasDisjoint revealBindingTagsSeparated "
    "hasPrefixAppend sigVerifyOnlyMLDSA44 sigVerifyMatchesAst sigVerifyRefusesTxPrefix "
    "sigVerifyNeverAdmitsTxPrefix sigVerifyRefusesAccountTxContext "
    "checkerAstVerified checkerChargesGasFirst checkerAlwaysChargesCost "
    "checkerRequiresFrozen checkerRequiresZeroValue checkerRequiresCallOrStatic "
    "checkerSoleStatementCode checkerBalancesUnchanged checkerPanicFailsClosed "
    "checkerUnverifiableSticky checkerUnverifiableStickyList "
    "factoryRequiresWritableZeroCall factoryRefusesNonCall factoryRefusesValue "
    "factoryRefusesReadOnly factoryRefusesReserved ghostSystemHighMatchesPrefix "
    "reservedCoversPrecompiles reservedCoversSystemAccounts "
    "constructorForbidsExternalCalls constructorHaltsOnForbidden "
    "factoryRegistersOnlyOnSuccess distinctPrecompileAddresses "
    "observedTxTypesMatch observedSchemesMatch observedSunsetMatch "
    "observedRevealsAndHashMatch observedSigVerifyMatch observedCheckerMatch "
    "observedFactoryMatch observedReservedMatch"
).split()}


def main(work):
    work.mkdir(parents=True, exist_ok=True)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    (bad / "LegacyType.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : admittedTxType 0x02 = true := by decide\n")
    bridge["must_reject"](bad, "LegacyType.lean", "admitting legacy EIP-1559 type 0x02")
    (bad / "DirectReveal.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : admittedTxType 0x58 = true := by decide\n")
    bridge["must_reject"](bad, "DirectReveal.lean", "admitting direct reveal type 0x58")
    (bad / "RescueSunset.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : schemeAdmittedAt (some 100) 100 nodeGhostSchemeMLDSA44Rescue = true := by decide\n")
    bridge["must_reject"](bad, "RescueSunset.lean", "admitting scheme 0x0003 at rescue sunset height")
    (bad / "SigVerifyTxCtx.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : sigVerifyContextAllowed nodeGhostAccountTxContext = true := by decide\n")
    bridge["must_reject"](bad, "SigVerifyTxCtx.lean", "precompile 0x51 accepting ghost/tx/v1 context")
    (bad / "SigVerifySLH.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : (sigVerifySizes nodeGhostSchemeSLHDSA).isSome = true := by decide\n")
    bridge["must_reject"](bad, "SigVerifySLH.lean", "precompile 0x51 accepting scheme 0x0002")
    (bad / "CheckerPanicZero.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : (evalStatementChecker samplePanicCheckerReq initialCheckerState).ret = some 0 := by decide\n")
    bridge["must_reject"](bad, "CheckerPanicZero.lean", "precompile 0x61 returning 0 on verifier panic")
    (bad / "CheckerBadCode.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : (evalStatementChecker { sampleValidCheckerReq with stmtCode := 0x05 } initialCheckerState).outcome = .ok := by decide\n")
    bridge["must_reject"](bad, "CheckerBadCode.lean", "precompile 0x61 admitting unknown statement code 0x05")
    (bad / "FactoryCtorCall.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : (evalPolicyFactory { sampleValidFactoryReq with ctorOps := [codeCALL] } initialFactoryState).registered = true := by decide\n")
    bridge["must_reject"](bad, "FactoryCtorCall.lean", "policy factory 0x62 allowing CALL in constructor")
    (bad / "FactoryReserved.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : (evalPolicyFactory { sampleValidFactoryReq with derivedAddr := nodePolicyFactoryAddress } initialFactoryState).registered = true := by decide\n")
    bridge["must_reject"](bad, "FactoryReserved.lean", "policy factory 0x62 registering a reserved address")
    (bad / "RevealWrongSize.lean").write_text(
        "import TxGateCases\nopen Ghost.TxGate\n"
        "example : decodeReveal nodeGhostRevealV1EnvelopeSize nodeRevealVersion false = some .v2 := by decide\n")
    bridge["must_reject"](bad, "RevealWrongSize.lean", "decoding a v1 reveal envelope as v2")
    print(f"Checked {len(seen)} transaction gate, scheme and precompile results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
