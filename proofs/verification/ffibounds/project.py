"""Pin ghost and ghost-node FFI sources, extract layout constants, and run live Go checks."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
GHOST = HERE.parents[2]

GHOST_PINS = {
    "proofs/src/ffi.rs": "b6106afc28b3df8fdef7596ccde2afe4fe0de3f9d9dc6a8776004e43992173c6",
    "proofs/src/bounded.rs": "606d28aecd307e43e166275a30067c234f772df6b8a0f0edd26fa78dc23381a6",
    "proofs/src/stark.rs": "007ba03b7b2eed024e58a92e6360e8a137264f54bc56052d3c1c2da22825563a",
    "proofs/src/native.rs": "3efcb3391ce47fb58b78015d1c9fdfff1bd7b4ed4474d4fc006f5b8cefc75be7",
    "proofs/include/ghost_proofs.h": "579cffa01aa3786e99647f55163fd722899062f78bd714cb3ac405dc1ecef39e",
    "proofs/keys/bundle-root-key.hex": "3db833e14761829c92e67a6f5e99f5044e35c8ac09e6eaccd2afed6d7080655e",
    "proofs/keys/bundle-root-key.sha256": "b86b93ea7808d13f908d0f5870f6716c37533741bb2ef6896a30674882830a34",
    "proofs/keys/public-root-key.hex": "35317ec58d062e044a1cb31ccb53dd6c21b9d78b8d0fc34496356b9bf995e1a0",
    "proofs/keys/public-root-key.sha256": "e03248fe649ea013ffb5ffb794a65d8327e5d666672cfb7c2bb8d242d85513c8",
}

NODE_PINS = {
    "ghostverifier/src/lib.rs": "397dc287ee9c70ca873ff6543f360704928b872c2278643bb509111294902208",
    "ghostverifier/ghost_proofs.h": "579cffa01aa3786e99647f55163fd722899062f78bd714cb3ac405dc1ecef39e",
    "ghostverifier/ghost_data.h": "fbb9133c7fb933d7fb5e2d545a9c8db63a5dfb7340de78de80c104f9ce7818f4",
    "ghostverifier/ghost_hold.h": "9d845b4b05c33793eafb4ae98159bebe0aa3c2983f9d981618ed1dce953a2265",
    "ghostverifier/ghost_policy.h": "bbcb5523540ef3f56e37ef763213b3a1b8ebafb71fb99da1e3a1f621d4d23809",
    "ghostverifier/ghost_action.h": "d2a0b512080242fe533ad96b3c137a77b7cd093d2eac268acc69cfa7789b1ee5",
    "ghostverifier/ghost_preimage.h": "b3f1a605d4a8df49ca443066c5c5b36c9a1c173b8a0aecd51e560e9c6266ce66",
    "core/ghostpriv/verifier.go": "8001dd0d0715bbcad20b95824795f8dce8668a1debb178ad7a9624492a202c97",
    "core/ghostpriv/verifier_cgo.go": "70c59db3140da3632bf59efa3630ad3bd6630a48762afe2950bc35acbe9d5573",
    "core/ghostpriv/verifier_cgo_root.go": "ebb74e1368b905e63eb49338801e32b85307cec94d18082ae968a8ea5a3c0f3e",
    "core/ghostpriv/verifier_cgo_productionroot.go": "9fbe32dd5f4def8e550796626d770a8cc1e812248ec5d3ca7c53dfce1fcbab9c",
    "core/ghostpriv/verifier_nocgo.go": "a5f498e435847f349ddc5088654f00d2d4a78bb67b70b8822f78a9db3985b092",
    "core/ghostpriv/verifier_release_guard.go": "3d9173db1c17e18fc844821d85379046978f7951d49a512ff2fc3e4e33fd1ed1",
    "core/ghostpriv/preimage.go": "8046ea6af2fbdd04b81fa0868efed5b037a6f8eada882affa1c8a6cdc10db704",
    "core/ghostpriv/reveal.go": "737b7ad9d7050d0bfdb645d8c7396c31205bb69efa0813c855f1cc49e2aefc50",
    "core/ghostpriv/policy_reveal.go": "e7bc761bc3d3a621b56c4f30cacf008324e902e9027dbad98a686deb890ae1e3",
    "core/ghostpriv/policy_action.go": "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c",
    "core/ghostpriv/bundle.go": "27c4c9f95b1d769ed1bc8d4bd56f879dd073744abf413c0eb11b800eaee35a20",
    "core/ghostpriv/publicroot.go": "5ce59723bcddfb381835c0a60bc42cc18343d89c57fa5a0547c50f7170f1a467",
    "core/types/tx_ghost_private.go": "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974",
    "core/types/tx_ghost_policy.go": "284acf2fc904deada415df5db91bef67d98699ba50b1441c4cf3cc76a417d212",
    "core/types/tx_ghost_action.go": "3f2ee91865ea187ab5e6a7269bacbe03433722860f5aa15162a0c70e3f391e23",
    "core/types/tx_ghost_bundle.go": "05a356655df43c25d63a1e5e9b3a5a7b40bdc12f398bf8ddedaead0234377646",
    "core/types/tx_ghost_public_root.go": "d725896c2eb9a00b9cbef0cbc297438d6e90d23054ffba95036801bbf378a451",
    "core/ghosttree/depth_refuse.go": "d9ad8238c4c47e3a4f73ac9a7c83dcaf4a976d88645d7f40b8e2731528af3ae6",
    "core/ghosttree/depth_14.go": "e5b1e2501da5a2d9c06efa7d01ff45ea07f41873abf332663186b0df8ae5d5be",
    "core/ghosttree/depth_32.go": "80164ffcb9ea6706ca824b8076880f712d4f060ed01c29c3f8aeba5879f8bde5",
    "core/vm/statement_checker.go": "898b57ebcfefbb73854c93fab6482c64b64115267a147251f9271962e69d773c",
    "core/txpool/proofcheck.go": "3c9c39c7866abbaf960aa7520ade6e94ef7ef4665663641ca0402d987071fed1",
    "eth/proof_verifier.go": "18d654f35a4491f54b28a4ab5d4b256c430ddf0c6d7f95edb0d3e0c0c7fa8377",
}

GHOSTPRIV_TESTS = (
    "FfiBoundsRecord",
    "DefaultVerifierRejectsEveryReveal",
    "VerifyHoldWithoutVerifier",
    "PreimageBindingLayout",
    "PreimageBindingSeparatedFromAction",
)


def run_go_tests(node, pkg, tests, extra_args=(), env_extra=None):
    env = dict(os.environ, GOTOOLCHAIN="local")
    if env_extra:
        env.update(env_extra)
    cmd = [
        "go", "test", "-mod=readonly", "-count=1", "-v",
        *extra_args,
        "-run", "^Test(" + "|".join(tests) + ")$",
        pkg,
    ]
    res = subprocess.run(cmd, cwd=node, text=True, stdout=subprocess.PIPE, env=env)
    print(res.stdout, end="", flush=True)
    res.check_returncode()
    for name in tests:
        if f"--- PASS: Test{name} (" not in res.stdout:
            raise SystemExit(f"Missing expected pass for Test{name} in {pkg}")


def project(node, work):
    for name, digest in GHOST_PINS.items():
        if sha256((GHOST / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the FFI boundary mapping for ghost/{name}")
    for name, digest in NODE_PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the FFI boundary mapping for ghost-node/{name}")

    work.mkdir()
    layout = work / "FfiLayout.lean"
    with layout.open("wb") as out:
        subprocess.run(
            ["go", "run", str(HERE / "project.go"), str(node), str(GHOST)],
            check=True,
            env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off", "GOTOOLCHAIN": "local"},
            stdout=out,
        )
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("FFI layout constants or root-key digests changed")

    dst = node / "core/ghostpriv/ffibounds_record_test.go"
    if dst.exists():
        raise SystemExit("FFI bounds overlay already present")
    overlay = work / "ffibounds.json"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "FfiRows.lean"

    run_go_tests(
        node,
        "./core/ghostpriv",
        GHOSTPRIV_TESTS,
        extra_args=("-overlay", str(overlay)),
        env_extra={"GHOST_FFIBOUNDS_ROWS": str(rows)},
    )
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Observed ghostpriv FFI boundary rows changed")

    run_go_tests(node, "./core/vm", ("StatementCheckerFailsClosedWhenUnverifiable",))
    run_go_tests(node, "./core/txpool", ("ProofGateVerifierPanicDoesNotPenalizeSenderOrPeer",))
    run_go_tests(node, "./core/ghosttree", ("ReleaseDepthIsThirtyTwo", "ReleaseBuildRefusesTestDepth"))
    run_go_tests(node, "./eth", ("NoProofVerifierRefusesPublicNetwork",))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: project.py <ghost-node-dir> <work-dir>")
    project(*(Path(p).resolve() for p in sys.argv[1:]))
