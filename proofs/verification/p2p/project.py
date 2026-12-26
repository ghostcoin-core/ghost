"""Project and exercise P2P transport, discovery, peer-ban, and RPC limits against the pinned node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REVISION = "0f6d4b8ed1185862c95f4212327c1343ea497012"
PINS = {
    "p2p/qsconn/handshake.go": "cb5ec6a3a948a447f72fc318d3814da2dd2455735f43fe32628766993aa1f556",
    "p2p/qsconn/conn.go": "75452c9acae6976ba3b1f5a355d2129c107cd7f26c56ddadc1a9156218b257ee",
    "p2p/qsconn/identity.go": "25a331a5e7ef3a5b486b818185de4c5d802e3ce0d210292089e76a7710f4c2f9",
    "p2p/qsconn/record.go": "c181053e932940de19ca3c15eeeb635014a95763347ac59f26fbec93f99ccdbf",
    "p2p/qsdisc/limits.go": "7299c493f98dcbf1658c2960b9388984bec2c39376f53f60ba5bdfd1031a2737",
    "p2p/qsdisc/packet.go": "8c5e795feee2cb698a9b03153ef3523851cfc3457e2f57bb277bc75a44256b07",
    "p2p/qsdisc/table.go": "857ce0c3181dcfa0e6e10ee402b562a2f0b0dff1e966bfc0158eac0a26a6affc",
    "p2p/qsdisc/udp.go": "fd3c52f0c20064e40e29d94a8a7d05d84db262d902b6aa2dec65efa4ed7a6573",
    "eth/peerban.go": "c238032bfb482b75aa0966b18e6eedc6e50c331313d17aafaa882163dec65d5e",
    "eth/handler.go": "d5cff2e5f49f75bc5997dee6d12ebe03763250cdee9ca3979ec8b686b33e90e7",
    "eth/handler_eth.go": "026e3e65e162493d11673f9b5cf81a34c28d68366b686c80e499a07893ba3453",
    "eth/peerset.go": "a28746a23094c45c9e2ca5337c73905834bc1deca8e6fce3a1f6781ab99f4165",
    "core/txpool/proofcheck.go": "3c9c39c7866abbaf960aa7520ade6e94ef7ef4665663641ca0402d987071fed1",
    "params/ghost/proofadmit.go": "1bd85a899e4d31821ba366d8fd9bd57973ef3f6ef038f2420e5b137bbf8e3d3a",
    "internal/ethapi/ghostlimit.go": "da3db142482db9115a7b0563c65af9e91bc26651feb3302bbe30382aa499ae85",
    "internal/ethapi/api.go": "73ae255e0c00c99d80498c5fea028489e6b01c6f785d27d1e0c9735b64bae9b5",
    "eth/filters/filter.go": "d57bdd848b5426d9661ef39fdaeeac40da0bb73cd5d98c95b9aa5e714361683d",
    "eth/filters/api.go": "7755d8110bda8dcac6a3926b6cfba47e9a1491f061c683a88efd8589720eb5a1",
}

ETH_TESTS = (
    "P2PRows",
    "PeerBanTrackerStrikesExpiryAndBackoff",
    "RepeatedInvalidSignaturesBanPeerInHandler",
    "ProofFailLimitBansPeerInHandler",
    "MixedBatchProofDropStillBansPeer",
    "BannedPeerLeavesNoStaleSnapRegistration",
)

NODE_SUITES = (
    ("./p2p/qsconn", (
        "HandshakeAndFrames",
        "ReadWriteBeforeHandshake",
        "HybridKeysNeedBothSharedSecrets",
        "WrongDialledNodeIDRefused",
        "AuthMessageChecks",
        "RekeyAcrossBoundary",
        "ReadLimitedAndProgressiveChunkedRead",
    )),
    ("./p2p/qsdisc", (
        "QSDiscoveryTableLimits",
        "QSDiscoveryPacketLimits",
        "VerifyStartBudgets",
        "VerifySlotsPerSource",
    )),
    ("./core/txpool", (
        "ProofTxClassAndSizeBounds",
        "ProofGateVerifierPanicDoesNotPenalizeSenderOrPeer",
    )),
    ("./internal/ethapi", (
        "RPCSourceIsTheClientAddress",
        "GhostReadRateIsPerSource",
        "GhostRestoreLimiterIsolatedFromGhostReads",
        "EthReadLimiterThrottlesHTTPAndIsolatesGhostReads",
    )),
    ("./eth/filters", (
        "LogFilterValidation",
        "LogFilterRangeCheck",
        "GetLogsBlockRangeCap",
        "NewFilterActiveLimit",
    )),
)


def run_go_tests(node, package, tests, overlay=None, extra_env=None):
    cmd = ["go", "test", "-mod=readonly", "-count=1", "-v"]
    if overlay is not None:
        cmd.extend(["-overlay", str(overlay)])
    cmd.extend(["-run", "^Test(" + "|".join(tests) + ")$", package])
    env = dict(os.environ)
    if extra_env:
        env.update(extra_env)
    result = subprocess.run(cmd, cwd=node, env=env, stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in tests:
        if result.stdout.count(f"--- PASS: Test{name} (") != 1:
            raise SystemExit(f"Expected one pass for Test{name} in {package}")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the P2P projection for changed file {name}")
    work.mkdir(parents=True, exist_ok=True)

    # 1. Extract Go AST constants and verify AST guards into P2PLayout.lean.
    layout = work / "P2PLayout.lean"
    ast_out = subprocess.run(
        ["go", "run", str(HERE / "project.go"), REVISION, str(node)],
        cwd=HERE, stdout=subprocess.PIPE, text=True, check=False,
    )
    ast_out.check_returncode()
    layout.write_text(ast_out.stdout)
    if layout.read_bytes() != (HERE / "P2PLayout.lean").read_bytes():
        raise SystemExit("Projected P2PLayout.lean differs from the pinned layout")

    # 2. Run the live Go overlay exercising peerban, qsconn, qsdisc, and ethapi.
    target = node / "eth/p2p_record_test.go"
    if target.exists():
        raise SystemExit("Unexpected P2P record overlay already present in node")
    overlay = work / "p2p-overlay.json"
    rows = work / "P2PRows.lean"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    run_go_tests(node, "./eth", ETH_TESTS, overlay=overlay, extra_env={"GHOST_P2P_ROWS": str(rows)})
    if rows.read_bytes() != (HERE / "P2PRows.lean").read_bytes():
        raise SystemExit("Live P2PRows.lean decisions changed")

    # 3. Run the unmodified node test suites for qsconn, qsdisc, proofcheck, ethapi, and filters.
    for package, tests in NODE_SUITES:
        run_go_tests(node, package, tests)

    print("Projected P2PLayout.lean, verified 58 live node observations, and passed all P2P/RPC node suites.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: project.py <ghost-node-dir> <work-dir>")
    project(*(Path(p).resolve() for p in sys.argv[1:]))
