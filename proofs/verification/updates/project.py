"""Exercise the selected installer checks with temporary records only."""

from hashlib import sha256
from itertools import product
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PUBLISHERS = {
    ".github/hosting/check-site.mjs": "c7e275298478820843d0906463288ca4f16b0eb427c148b12c5f99d0dd8868fc",
    ".github/hosting/check-live.mjs": "c6232ccfba6fe840c1528c7f11eef4829e01b673e7381cb9b84d46d58cfa87bf",
    ".github/workflows/deploy-wallet.yml": "31517636fc9839f586d1e59339411aaa26aec5131e38e750cb31e5f45f8c9207",
    ".github/workflows/deploy-webapp.yml": "554b1994b529fc03a95971277aa11d9cc31d752210c8992691d8283d5fbc3569",
}
PINS = {
    "install/approval_test.go": "e1d40eb93585ff4c87e11d364b181fb9e6678d45a9ca9c0a1bef9af33990d6d1",
    "install/check-approval.sh": "dc1189b5fe6cf16d38dc5b6869029b9912567edfbb4f8aeb0cea64444d0458de",
    "install/check-publication.sh": "c62761aa675510b82ccf00e7c4b4f1670e007e84cb4f506fbb92f65b638fb5d5",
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
    for package, tests in (
        ("./install/verify", ("TestOfflineApproval",)),
        ("./install", ("TestOfflinePublication", "TestPublicationReceipts")),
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
