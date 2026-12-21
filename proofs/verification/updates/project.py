"""Exercise the selected installer checks with temporary records only."""

from hashlib import sha256
from itertools import product
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "install/install.sh": "5163aa00861ba75dc5d230424f7aabe65ded26fce2c51e9f13864c989cd7af8f",
    "install/internal/approval/approval.go": "61c888174cf678c32ddda691f1790926f1469be2d9f4aa13e6f2cb4ffd878d3e",
    "install/verify/approval.go": "362b773a3dee59df29f8b6d1ee41515aaeeab583e3f1c1df449e3747429985b0",
    "install/verify/main.go": "afe7dc9894687453fdbd264d656ae29cf2c09148f425e63d6f0b5c9b0e3c6b1b",
    "install/verify/approval_test.go": "7ac56925f330503a93d9d597cd91e732585f10ff52a2f466917ca3cbf41effe1",
    "install/verify/lock_unix.go": "f8b4ce05574387901401365792b04666a04170ab83b43761632adca8ee6871e5",
    "install/verify/lock_other.go": "7cb4e51722fe74f6a1d5dcfb846186401e5f82cdc715a0f8000157b02683cfdf",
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
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v", "-run", "^TestOfflineApproval$",
        "./install/verify"
    ], cwd=node, stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestOfflineApproval (") != 1:
        raise SystemExit("Expected one installer approval test")
    print("Checked 240 installer decisions and the selected approval verifier.")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
