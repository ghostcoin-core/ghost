"""Kernel checks for C FFI bounds, fail-closed status handling, and release gates."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]

MODULES = (
    "FfiLayout DecodeBounds StatusSafety ReleaseGate FfiRows FfiCases"
).split()

REQUIRED = {"Ghost.FfiBounds." + name for name in (
    "statementWidthsExact ffiPrecheckNullRejects ffiPrecheckSound proofCeilingAtMostMax "
    "ffiPrecheckProofBounded emptyProofRejected oversizedProofRejected nodeProofFieldsFitFfi "
    "rootKeyParamsBounded initBudgetInv decodeStepPreservesInv runDecodePreservesInv "
    "boundedDecodeCeilings hintOverCapRejectedBeforeAlloc seqFloodRejected depthOverflowRejected "
    "clampedHintSafe nonCanonicalRejected trailingNonZeroRejected trailingAnyRejectedExact "
    "zeroPaddedUnique "
    "rustOutcomeStatusInjective rustOutcomeZeroIffOk catchUnwindPanicStatus catchUnwindAcceptedIff "
    "onlyZeroAccepted onlyFourPanicked goCgoVerifyAcceptIff goCgoNonZeroAlwaysRefused "
    "preimageAcceptIff cgoPanicBecomesUnverifiable panicNeverAcceptedOrSilentZero "
    "panicAlwaysUnverifiableInEvmAndPool directPanicNeverAcceptedOrSilentZero "
    "unavailableNeverReturnsZero checkerReturnOneIff checkerReturnZeroOnlyOnProofReject "
    "releaseExcludesTest14 releaseAlwaysDepth32 releaseOnSupportedOSNeedsCgo "
    "nocgoFailsClosedEverywhere nocgoDefaultCallsRefuse ghostproofsAloneRefusesDefaultRoots "
    "productionDigestsDistinct rustRootKeyIsProdIff productionKeyLoadIff "
    "noCrossPathProductionKey wrongKeyLengthFailsClosed wrongDigestFailsClosed "
    "rustRejectOrPanicFailsClosed publicNetworkRequiresFullReleaseGate "
    "goSizesAgree nocgoObservationsHold preimageObservationsMatch envelopeObservationsMatch "
    "pinnedProductionKeysAccepted boundedDecoderConcreteTests"
).split()}


def main(work):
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
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    negatives = [
        (
            "PanicAccepted.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : goCgoVerify true true true (statusPanicked : Int) = .ok := by decide\n",
            "a caught Rust panic accepted by the cgo bridge",
        ),
        (
            "PanicReturnsZero.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : evalStatementChecker (verifyPreimage true true true "
            "(goCgoVerify true true true (statusPanicked : Int))) = .returnZero := by decide\n",
            "a caught Rust panic silently returning 0 from the statement checker",
        ),
        (
            "PanicPenalizesPeer.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : evalProofGate (verifyPreimage true true true "
            "(goCgoVerify true true true (statusPanicked : Int))) = .poolFailedPenalize := by decide\n",
            "a caught Rust panic penalizing a peer in the transaction pool",
        ),
        (
            "NullPtrPasses.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : ffiPrecheck .coinV2 false true true 42 576 1638400 = none := by decide\n",
            "a null C FFI pointer passing the precheck",
        ),
        (
            "WrongStatementLen.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : ffiPrecheck .coinV2 true true true 42 575 1638400 = none := by decide\n",
            "a short v2 coin reveal statement passing the precheck",
        ),
        (
            "EmptyProof.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : ffiPrecheck .coinV2 true true true 42 576 0 = none := by decide\n",
            "an empty proof buffer passing the precheck",
        ),
        (
            "OversizedProof.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : ffiPrecheck .coinV2 true true true 42 576 (proofMaxBytes + 1) = none := by decide\n",
            "an oversized proof buffer above PROOF_MAX_BYTES passing",
        ),
        (
            "OversizedActionProof.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : ffiPrecheck .knowAction true true true 42 228 (actionProofBytes + 1) = none := by decide\n",
            "an action proof over ACTION_PROOF_BYTES passing",
        ),
        (
            "VecFloodAdmitted.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : (decodeStep starkBudget (initBudget starkBudget) (.beginSeq (some 100000))).isSome = true := by decide\n",
            "a 100,000-element sequence flood admitted before allocation",
        ),
        (
            "TrailingGarbage.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : decodeZeroPaddedOk [1, 5] [1, 5] [0, 0, 1] = true := by decide\n",
            "a non-zero trailing byte accepted by zero-padded decoding",
        ),
        (
            "ReleaseAndTest14.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : compiles releaseTest14Flags = true := by decide\n",
            "ghostrelease and ghosttreetest14 compiling together",
        ),
        (
            "WrongRootDigest.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : loadProductionRootKeyOk .bundle "
            "{ validBundleKeyCandidate with rustSha256 := publicKeyDigest } = true := by decide\n",
            "a mismatched production root-key SHA-256 digest accepted",
        ),
        (
            "CrossPathKey.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : loadProductionRootKeyOk .publicRoot validBundleKeyCandidate = true := by decide\n",
            "a bundle root key accepted on the public root path",
        ),
        (
            "NocgoAcceptsProof.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : defaultCanVerifyProofs nocgoLinuxFlags = true := by decide\n",
            "an unlinked nocgo build reporting proof verification capability",
        ),
        (
            "GhostproofsPublicNet.lean",
            "import FfiCases\nopen Ghost.FfiBounds\n"
            "example : publicNetworkStartupOk ghostproofsLinuxFlags true true = true := by decide\n",
            "a ghostproofs-only build without ghostrelease passing public network startup",
        ),
    ]

    for filename, content, reason in negatives:
        (bad / filename).write_text(content)
        bridge["must_reject"](bad, filename, reason)

    print(f"Checked {len(seen)} FFI boundary results and {len(negatives)} negative controls.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py <work-dir>")
    main(Path(sys.argv[1]).resolve())
