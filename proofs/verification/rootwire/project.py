"""Compare the root proof frames with the pinned node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/ghostpriv/bundle.go": "5c0a1ba2284a072cf2ab959d7c1ac59c65381edddfc518a5b8ac4e7728009300",
    "core/ghostpriv/publicroot.go": "e233f337664ea6bb977d5b5af6058d1bd43fd9dfca57424baca11aa2d85b8286",
    "core/types/tx_ghost_public_root.go": "d725896c2eb9a00b9cbef0cbc297438d6e90d23054ffba95036801bbf378a451",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
}
TESTS = ("RootFrameBytes",)


def project(node, work):
    work.mkdir()
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the root input encoder for {name}")
    test = node / "core/ghostpriv/rootwire_record_test.go"
    if test.exists():
        raise SystemExit("Root frame overlay already present")
    overlay = work / "rootwire.json"
    overlay.write_text(json.dumps({"Replace": {str(test): str(HERE / "record_test.go")}}))
    data = subprocess.run(
        ["go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", str(overlay),
         "-run", "^Test(" + "|".join(TESTS) + ")$", "./core/ghostpriv"], cwd=node, text=True,
        stdout=subprocess.PIPE, env=dict(os.environ, GHOST_ROOT_FRAMES=str(work / "frames.txt")))
    print(data.stdout, end="")
    data.check_returncode()
    for name in TESTS:
        if f"--- PASS: Test{name} (" not in data.stdout:
            raise SystemExit(f"Missing frame result for {name}")
    if (work / "frames.txt").read_bytes() != (HERE / "frames.txt").read_bytes():
        raise SystemExit("Root input frames changed")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
