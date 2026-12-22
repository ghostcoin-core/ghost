"""Exercise the selected installer checks with temporary records only."""

from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PUBLISHERS = {
    ".github/hosting/check-site.mjs": "fe70dfdeac495f6c67b4da8fb052525d4eb91fd54a670372c0f857ebb0cce083",
    ".github/hosting/check-live.mjs": "c6232ccfba6fe840c1528c7f11eef4829e01b673e7381cb9b84d46d58cfa87bf",
    ".github/workflows/deploy-wallet.yml": "37d2c975d6f9c62e4686fc7a57b0cfc7b9392f399bcbbd25328d8b037c11c9b9",
    ".github/workflows/deploy-webapp.yml": "2f4397aa27916c61fa073e31f2f08a2401babaeb9042d5b4d0f2e2df9b9177e6",
}
PINS = {
    ".github/workflows/publish.yml": "97ee8788d25a8d5bc89ddac6112b5b8f429e5698306e6022036673efe44b1922",
    "install/publish-checked.sh": "9a3bc0680c5460e8a7b5077437d84864d6c62abdb84ebc1a8295bbad052adffa",
    "install/publish_test.go": "2112546ccb341e0823af6e3f9ae5951d641d1be0181da7997c546f1dd6addb5c",
    "install/testdata/publish.sh": "e0e16c819be74bc15c136e587fe8db40a9c20f6f20d9c3397fadcc9b8b606bb2",
    ".github/workflows/release.yml": "a7d2b5c9ed2d4920e32444ffd7b9a27dbef18d2be346fe4ecdf971bc53e89fe4",
    "install/internal/releasearchive/archive.go": "69a178661bf1bab65e74aa9f931f317c9ffa25a391ea077281e7357bacba5bb0",
    "install/internal/releasearchive/archive_test.go": "7f92b28a2f40fd032d1ee155f607d76e94d6d69ba6307c76bf95cfae04e6c0e0",
    "install/pack/main.go": "9753e2a03ca57df85c886da06021298db324d2e1302c9835654ef4f442411e3f",
    "install/recovery/authority/approval_test.go": "9bea9d19692a2818f111ba3e43266a9a94588fbfb056cb63c9bdb4523a551ad9",
    "install/recovery/authority/candidate.go": "a47b6a378d1bf0305e3ac404d32f4380794e15cdfc577b1361839aa55f994d4a",
    "install/recovery/authority/keys.go": "c41a2478b6299b4aad4c7d69831e56819af2fe0fc5495b50299aac0d46970ab3",
    "install/recovery/authority/main.go": "ff0b29609cc4bd5db21bf2dd74902c2a745309cf61d12b68c27db7cdc7bb6c72",
    "install/recovery/go.mod": "617dc6f5ae40cf1acf8e1baacd64e6bfc3cbe1b0a0dce1a0ab9843c9a691d276",
    "install/recovery/go.sum": "8ad79e3e175c994911116b9ab2ce0902b4d0e67c4ccb51be5db4302e1eb09ae9",
    "install/recovery/internal/local/local.go": "e19f95c271dd2f94dd5739d4998017b51e7a447d0db9f01b3f15c9a26bea9aeb",
    "install/approval_test.go": "e164342c99cbaa383516e7fd52bce7d01545cb1422e2d8ea18c1dce7230f82e1",
    "install/check-approval.sh": "dc1189b5fe6cf16d38dc5b6869029b9912567edfbb4f8aeb0cea64444d0458de",
    "install/check-publication.sh": "2de7725b26fc7d359f8d27e45a42ea94974d1ba5e923c42f0f3ce852aca972c3",
    "install/checkcandidate/main.go": "bb779afb0733476751cb4287510c0f1447546fe06599af9993c46fcff2a7d414",
    "install/install.sh": "eb3b56058c62fc22bb0c4e0ea719380ba03a944d8bc17786e91fa3e25b61216c",
    "install/install_test.go": "b0ea3b2743d5086219e509772026d4d39d2719aca567793378d3845734370c0b",
    "install/internal/approval/approval.go": "502c53acba88830304d5d4c33dcb232da62eefe1c372ae9903d8aa417f528ee8",
    "install/pin-verifier-hashes.sh": "e0df7563ea6587f673ff2e47c5537a69b6e322262bb01d2c539acef3961be069",
    "install/pin_test.go": "ad83a05ed375f8c811eea63ee8bc2333faf8dbbe523aed46d86a2c2943ca9e37",
    "install/verify/approval.go": "a7b938dba8e7c0cc3148da3993835f7188f5bba745cfcb61cf9a36e9dd174e73",
    "install/verify/approval_test.go": "aaab679ab04741ca81254db4b016b4d62be088467721f8ca2f3b60916f6d02d2",
    "install/verify/lock_other.go": "7cb4e51722fe74f6a1d5dcfb846186401e5f82cdc715a0f8000157b02683cfdf",
    "install/verify/lock_unix.go": "f8b4ce05574387901401365792b04666a04170ab83b43761632adca8ee6871e5",
    "install/verify/main.go": "5791a70c10750547cddf8777659374e2f1f6c0d63420552d998cfc01da589b1c",
}
CASES = [(0, 0, 0), (5, 0, 5), (7, 7, 7), (5, 7, 5), (8, 7, 7), (5, 6, 8)]


def functions(source):
    shell = "set -eu\nrefuse() { exit 79; }\n"
    for name in ("sha256", "approval_state", "require_authority", "installed_build",
                 "check_not_older", "check_installed_release"):
        token = "\n" + name + "() {\n"
        if source.count(token) != 1:
            raise SystemExit(f"Review {name}")
        start = source.index(token)
        end = source.index("\n}\n", start)
        shell += source[start:end + 3]
    return shell + """
base=$1
work=$2
release_build=$3
mode=$4
update_root=$5
require_authority
check_not_older "$6"
check_installed_release "$6"
"""


def observe(work, script, index, state):
    mirror, pinned, running = state
    records = work / f"state{index}"
    records.mkdir()
    if mirror:
        (records / "release-build").write_text(str(mirror) + "\n")
    if pinned:
        h = sha256(b"installer1").hexdigest()
        (records / "update-approval").write_text(f"{pinned} {h} authority1\n")
    out = []
    for mode, root, digest, build in product(("manual", "update"), (1, 2), (1, 2), range(5, 10)):
        target = work / f"bytes{digest}"
        result = subprocess.run(
            ["sh", "-c", script, "sample", records, target, str(running), mode,
             f"authority{root}", str(build)], cwd=work, env={"PATH": os.environ["PATH"], "HOME": str(work)},
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False
        )
        if result.returncode not in (0, 79) or result.stderr or result.stdout:
            raise SystemExit(f"Installer check did not finish normally for sample {index}")
        out.append("true" if result.returncode == 0 else "false")
    return out


def project(node, work):
    root = HERE.parents[2]
    for name, digest in PUBLISHERS.items():
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the publication model against {name}")
    subprocess.run([
        "node", "--test", "webapp/test/hosted-candidate.test.mjs", "webapp/test/hosting.test.mjs",
    ], check=True, cwd=root)
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the updated installer mapping for {name}")
    work.mkdir()
    source = (node / "install/install.sh").read_text()
    script = functions(source)
    verifier = (node / "install/internal/approval/approval.go").read_text()
    if verifier.splitlines().count("const Lifetime = 30 * 24 * time.Hour") != 1:
        raise SystemExit("Review approval lifetime")
    for value in (1, 2):
        target = work / f"bytes{value}"
        target.mkdir()
        (target / "install.sh").write_bytes(f"installer{value}".encode())
    lines = ["namespace Ghost.Updates.Samples\n"]
    for i, case in enumerate(CASES):
        out = observe(work, script, i, case)
        lines.append(f"def state{i} : List Bool := [")
        rows = [", ".join(out[j:j+10]) for j in range(0, len(out), 10)]
        lines.append("  " + ",\n  ".join(rows) + "]\n")
    lines.append("end Ghost.Updates.Samples\n")
    rows = work / "RecordRows.lean"
    rows.write_text("\n".join(lines))
    expected = HERE / rows.name
    if rows.read_bytes() != expected.read_bytes():
        raise SystemExit("Numbered installer decisions changed")
    # Use an overlay so the package's own checks and the Lean projection
    # exercise the same unmodified Go sources.
    authority = node / "install/recovery/authority"
    target = authority / "offline_observations_test.go"
    if target.exists():
        raise SystemExit("Unexpected release observations in the node")
    overlay = work / "offline.json"
    output = work / "offline-rows.txt"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "offline_test.go")}}))
    tests = ("TestReleaseObservations", "TestGuardrails", "TestIndependentApproval")
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", str(overlay),
        "-run", "^(" + "|".join(tests) + ")$", ".",
    ], cwd=authority, env=dict(os.environ, OFFLINE_OBSERVATIONS=str(output)),
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in tests:
        if result.stdout.count(f"--- PASS: {name} (") != 1:
            raise SystemExit(f"Expected one successful {name}")
    if len(output.read_text().splitlines()) != 17:
        raise SystemExit("Incomplete offline approval observations")
    for package, tests in (
        ("./install/internal/releasearchive", ("TestArchiveContents", "TestRejectInvalidStage")),
        ("./install/verify", ("TestOfflineApproval",)),
        ("./install", ("TestOfflinePublication", "TestPublicationReceipts", "TestPublishedInventory")),
    ):
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-v", "-run",
            "^(" + "|".join(tests) + ")$", package,
        ], cwd=node, stdout=subprocess.PIPE, text=True, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for name in tests:
            if result.stdout.count(f"--- PASS: {name} (") != 1:
                raise SystemExit(f"Expected one successful {name}")
    print("Checked 240 installer decisions, approval verification and the publication gates.")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
