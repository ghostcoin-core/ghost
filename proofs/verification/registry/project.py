"""Compare the binding decisions and real block fixtures with the pinned node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/state_processor.go": "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34",
    "core/ghostpriv/publicroot.go": "5ce59723bcddfb381835c0a60bc42cc18343d89c57fa5a0547c50f7170f1a467",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "core/types/tx_ghost_public_root.go": "d725896c2eb9a00b9cbef0cbc297438d6e90d23054ffba95036801bbf378a451",
    "params/ghost/accounttx.go": "12debc4b450f9ebac8e53fcdc66424575898d65004be3c9f431b75dca4d1317c",
    "core/ghostpriv/publicroot_block_test.go": "505802449562246cb185c62db8c88f789f47214ee9cec74f22f59efdac5d5c25",
    "core/ghostpriv/registered_root_test.go": "db28d86c2795dee524637f338864cf20f918467af28adaaa0c305a47e46eeb72",
}
TESTS = ("RegistryRows", "PublicRootBlockImportsAndRefuses", "PublicRootSchemeAndRegistryGuards",
         "PublicRootWithoutVerifierIsInvalid")


def project(node, work):
    work.mkdir()
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the key and ordered root mapping for {name}")
    test = node / "core/ghostpriv/registry_record_test.go"
    if test.exists():
        raise SystemExit("Registry overlay already present")
    overlay = work / "registry.json"
    overlay.write_text(json.dumps({"Replace": {str(test): str(HERE / "record_test.go")}}))
    data = subprocess.run(
        ["go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", str(overlay),
         "-run", "^Test(" + "|".join(TESTS) + ")$", "./core/ghostpriv"], cwd=node, text=True,
        stdout=subprocess.PIPE, env=dict(os.environ, GHOST_BINDING_ROWS=str(work / "RegistryRows.lean")))
    print(data.stdout, end="")
    data.check_returncode()
    for name in TESTS:
        if f"--- PASS: Test{name} (" not in data.stdout:
            raise SystemExit(f"Missing registration result for {name}")
    if (work / "RegistryRows.lean").read_bytes() != (HERE / "RegistryRows.lean").read_bytes():
        raise SystemExit("Registry decisions changed")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
