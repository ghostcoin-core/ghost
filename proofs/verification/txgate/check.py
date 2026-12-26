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
    "TxGateLayout TypeGate Schemes Precompiles TxGateRows TxGateCases "
    "SelectorLayout SelectorRows PrecompileSelector"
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
    "registrationExact registrationMember selectorExact selectorOptional selectorOther "
    "selectorMembership selectorWarmSet selectorReserved selectorCallsExact observedSelections "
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
        if name in {"SelectorLayout", "SelectorRows"}:
            require(path.is_file(), f"Run project.py to regenerate {name} from the selected node")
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
    bridge["reject_examples"](bad, "import TxGateCases\nimport PrecompileSelector\nopen Ghost.TxGate\n", (
        ("EarlierRegistration",
         "nodePointRegistration (fun _ => (none : Option Nat)) [(5, 2), (5, 3)] 5 = some 2",
         "keeping an overwritten registration"),
        ("MissingBase", "(selectedAt (fun _ => false) 0x51).isSome = false",
         "removing a base address when optional entries are disabled"),
        ("RepriceWithoutActivation", "(selectedAt (fun n => n == 2565) 5).isSome = true",
         "enabling an entry from its repricing rule alone"),
        ("SkippedRule", "nodeSelectorCalls (fun _ => true) = [198, 2565]",
         "skipping the last configuration check"),
        ("LegacyType", "admittedTxType 0x02 = true", "admitting legacy EIP-1559 type 0x02"),
        ("DirectReveal", "admittedTxType 0x58 = true", "admitting direct reveal type 0x58"),
        ("RescueSunset", "schemeAdmittedAt (some 100) 100 nodeGhostSchemeMLDSA44Rescue = true",
         "admitting scheme 0x0003 at rescue sunset height"),
        ("SigVerifyTxCtx", "sigVerifyContextAllowed nodeGhostAccountTxContext = true",
         "precompile 0x51 accepting ghost/tx/v1 context"),
        ("SigVerifySLH", "(sigVerifySizes nodeGhostSchemeSLHDSA).isSome = true",
         "precompile 0x51 accepting scheme 0x0002"),
        ("CheckerPanicZero", "(evalStatementChecker samplePanicCheckerReq initialCheckerState).ret = some 0",
         "precompile 0x61 returning 0 on verifier panic"),
        ("CheckerBadCode", "(evalStatementChecker { sampleValidCheckerReq with stmtCode := 0x05 } initialCheckerState).outcome = .ok",
         "precompile 0x61 admitting unknown statement code 0x05"),
        ("FactoryCtorCall", "(evalPolicyFactory { sampleValidFactoryReq with ctorOps := [codeCALL] } initialFactoryState).registered = true",
         "policy factory 0x62 allowing CALL in constructor"),
        ("FactoryReserved", "(evalPolicyFactory { sampleValidFactoryReq with derivedAddr := nodePolicyFactoryAddress } initialFactoryState).registered = true",
         "policy factory 0x62 registering a reserved address"),
        ("RevealWrongSize", "decodeReveal nodeGhostRevealV1EnvelopeSize nodeRevealVersion false = some .v2",
         "decoding a v1 reveal envelope as v2"),
    ))
    print(f"Checked {len(seen)} transaction gate, scheme and precompile results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
