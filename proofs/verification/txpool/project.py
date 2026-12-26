"""Verify transaction pool constants, AST guards, and live observations against the pinned node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/txpool/txpool.go": "557954e6d078a69f7e650e69b8aec72b20054331c21ebe482bb74cc6522d2ceb",
    "core/txpool/subpool.go": "5d684427d563a74c9fd0984756b05948119c778d4ec9b0e0d68be11e019c247c",
    "core/txpool/errors.go": "c93ab5c15896aed92fbc3c80553ee07605436ae0a841fd8eeebd03ebc9d05b7c",
    "core/txpool/validation.go": "4c46b283c0942008e3350cd98f5dfaf30610d771c7354dea7f156ce50d739d7d",
    "core/txpool/proofcheck.go": "3c9c39c7866abbaf960aa7520ade6e94ef7ef4665663641ca0402d987071fed1",
    "core/txpool/sigcheck.go": "0b2bcf30504ae6213df5ddcb24bbd5b69c25cd30a7eef077b1dc64773b4363eb",
    "core/txpool/ghostpool/ghostpool.go": "724692e75a6723035de8545b90069c2a39557f64e8df656fb2b1221a1001b760",
    "core/txpool/legacypool/legacypool.go": "c3b7a5de8de97dd2727caaf3fd4d569d6c82941f4e02cb4a4f4993bf7b73765b",
    "core/txpool/legacypool/list.go": "48c4f2573b13b242e5ae4dc4528906b263589681b24c207e6a8358a0917d0a07",
    "core/txpool/blobpool/blobpool.go": "9fb6cf987448c9c8fcf86b2dac89e57a7eb4d2b4ae10575f8e5519d8972852d5",
    "core/types/transaction.go": "281c5260f45dc163731c0f1afcd2e1a01416663b87c7b6ef7ce6735ed8057e7c",
    "core/types/transaction_signing.go": "c26e8c95378ad20165ac69fc6adb856b61eaaede3db5e8e0f7d3a53260e25154",
    "core/types/tx_ghost_private.go": "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "core/types/tx_ghost_policy.go": "284acf2fc904deada415df5db91bef67d98699ba50b1441c4cf3cc76a417d212",
    "core/types/tx_ghost_action.go": "3f2ee91865ea187ab5e6a7269bacbe03433722860f5aa15162a0c70e3f391e23",
    "core/types/tx_ghost_bundle.go": "05a356655df43c25d63a1e5e9b3a5a7b40bdc12f398bf8ddedaead0234377646",
    "core/types/tx_ghost_public_root.go": "d725896c2eb9a00b9cbef0cbc297438d6e90d23054ffba95036801bbf378a451",
    "core/types/tx_ghost_direct_reveal.go": "aa7647f11587e676adebafb3b15df0ae435bc7718a61f00f8888f65e55c06642",
    "core/ghostpriv/preimage.go": "8046ea6af2fbdd04b81fa0868efed5b037a6f8eada882affa1c8a6cdc10db704",
    "core/ghostpriv/publicroot.go": "5ce59723bcddfb381835c0a60bc42cc18343d89c57fa5a0547c50f7170f1a467",
    "core/ghostpriv/policy_action.go": "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "params/vars/protocol_params.go": "508450c5dc472d2485699a045ded55a259695db9c3176cd3129a2abcca0dd292",
    "params/ghost/accounttx.go": "12debc4b450f9ebac8e53fcdc66424575898d65004be3c9f431b75dca4d1317c",
    "params/ghost/gaslimit.go": "f30f16e47b083b8de477922e5837839b28651c104fe08a17154b654fbf43de41",
    "params/ghost/proofadmit.go": "1bd85a899e4d31821ba366d8fd9bd57973ef3f6ef038f2420e5b137bbf8e3d3a",
    "eth/backend.go": "716b4f66c5451112c2bbbc66457f4b4278bd8ddfe1289c18833d7729e82a17fa",
    "core/txpool/proofcheck_test.go": "a03583fb1e8aad09074bd5c170e2e0bc6d4aef70f795dc7b62904afcfd970b61",
    "core/txpool/ghostpool/ghostpool_test.go": "f907c7b0005a9c6655ec14d9902f96ebe86418597eb43f2d288af528847a2d45",
    "core/txpool/ghostpool/publicroot_pool_test.go": "69ddf30ae59b94548e8716eaacff5a4b2a3f1237bc140b4183b61345765c9e77",
    "core/txpool/ghostpool/account_helper_test.go": "cfb23d446170fe5f9bc7d628a0cca1763aa4be05a831c2ddd9a24e52f6ac5d00",
    "core/txpool/ghostpool/bundle_root_admission_test.go": "e44780675ff67104a0fbaad73e029d1ba64c7d495be334524ea6306b7c3b8bcc",
    "core/txpool/legacypool/refuse_legacy_types_test.go": "492eeb683d61c0b3cbbe3578716d0a7df2586516e8e90550bac9ff340a0f2ebc",
    "core/txpool/legacypool/publicroot_bounds_test.go": "e2786e56164901c15c65137e5aeae301a48cc9e57e92e7808920d1b9995e3e82",
}

TESTS = (
    "TxPoolRecordRows",
    "ProofGateVerifierPanicDoesNotPenalizeSenderOrPeer",
    "ProofTxClassAndSizeBounds",
    "GhostPoolRefusesInvalidPublicRootWithOneVerification",
    "GhostPoolCompetingRevealsFirstSeenKept",
    "GhostPoolDropsLoserOnceMarkerSpent",
    "GhostPoolCapsAndRecheck",
    "GhostPoolBundleRootAdmission",
    "Secp256k1TxTypesRefusedByPool",
    "LegacyPoolRawSignatureBoundsUnchangedByPublicRoot",
)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the txpool verification mapping for {name}")
    work.mkdir()
    layout = work / "PoolLayout.lean"
    with layout.open("wb") as out:
        subprocess.run(
            ["go", "run", str(HERE / "project.go"), str(node)],
            check=True,
            env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"},
            stdout=out,
        )
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("PoolLayout.lean changed relative to the pinned node")

    dst = node / "core/txpool/ghostpool/txpool_record_test.go"
    if dst.exists():
        raise SystemExit("TxPool overlay target already exists in node checkout")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "PoolRows.lean"
    result = subprocess.run(
        [
            "go", "test", "-mod=readonly", "-count=1", "-v",
            "-overlay", str(overlay),
            "-run", "^Test(" + "|".join(TESTS) + ")$",
            "./core/txpool", "./core/txpool/ghostpool", "./core/txpool/legacypool",
        ],
        cwd=node,
        env={**os.environ, "GHOST_TXPOOL_ROWS": str(rows)},
        stdout=subprocess.PIPE,
        text=True,
        check=False,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("PoolRows.lean observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
