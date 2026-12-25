"""Compare the retry model with the production reveal loop."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "webapp/src/flow.mjs": "2143d348d67795158193ffca43273a5505e22e6bd2c9867a7222f1c98aada18f",
    "webapp/src/rpc.mjs": "1e816166bc44eff672f7744bbf09313cbb53a581fc94944558b271fa30a07273",
    "webapp/src/chain.mjs": "0883e79e3e99020c510a07f83cbc58ae1d0afa266e8cba1cba24843c32663399",
    "webapp/src/bytes.mjs": "5c21744ded5b273400e76e8eab85b14e3599ace28ef9461ceddc7998f9d1744d",
}


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


def project(work):
    files = {}
    for name, digest in PINS.items():
        data = (ROOT / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"Review wallet submission mapping for {name}")
        files[name] = data.decode()
    work.mkdir()
    flow = files["webapp/src/flow.mjs"]
    functions = between(flow, "function sameCoin(", "\n}\n") + "\n}\n"
    functions += "\n".join(
        between(flow, "  async function " + name, "\n  }\n") + "\n  }\n"
        for name in ("revealArgs(", "revealAndSend("))
    constant, = [line for line in flow.splitlines() if line.startswith("const FEE_ATTEMPTS = ")]
    harness = (HERE / "capture.mjs").read_text()
    base = (ROOT / "webapp/src").as_uri()
    harness = harness.replace("// FEE CONSTANT", constant)
    harness = harness.replace('from "./', f'from "{base}/')
    (work / "drive.mjs").write_text(harness.replace("  // EXTRACTED", functions))
    subprocess.run(["node", "drive.mjs"], cwd=work, check=True)
    for name in ("RetryLimits.lean", "RetryRows.lean"):
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"Changed limits or observations in {name}")


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
