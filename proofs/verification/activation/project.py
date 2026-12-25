"""Rebuild both the syntax projection and the compiled transition table."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "params/types/coregeth/chain_config_configurator.go": "f6293d924f0de3397d34820f743cedb0b7eb51ace1721f0d5c8ef75ff1767704",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
    "params/ghost/profile.go": "25b853c1d119e1aac4d7b79531176941eb8729161b0d2e5e2e743c853888306a",
    "params/ghost/accounttx.go": "12debc4b450f9ebac8e53fcdc66424575898d65004be3c9f431b75dca4d1317c",
}


def project(node, work):
    for path, digest in PINS.items():
        if sha256((node / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the activation mapping for {path}")
    work.mkdir(parents=True, exist_ok=True)
    rows = work / "ActivationRows.lean"
    output = subprocess.check_output(["go", "run", "-mod=readonly", HERE / "project.go"], cwd=node)
    if output != (HERE / rows.name).read_bytes():
        raise SystemExit("Activation rules or compiled schedule changed")
    rows.write_bytes(output)


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
