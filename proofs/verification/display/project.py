"""Compare the display model with the browser payment recheck."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "webapp/src/rpc.mjs": "8436a0b7932c3eb20edeb005d2f1dc539e7c26cf644aa7205fd62535330a2f5d",
    "webapp/src/flow.mjs": "0a810d61e44ed1aa09bf8688b3dbf61be419a983fd732d3ab9cc3ac6bf8985be",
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
            raise SystemExit(f"Review wallet confirmation mapping for {name}")
        files[name] = data.decode()
    work.mkdir()
    flow = files["webapp/src/flow.mjs"]
    functions = "\n".join(
        between(flow, "  async function " + name, "\n  }\n") + "\n  }\n"
        for name in ("evidenceReceipts(", "confirmAction(", "recentHint(",
                     "recheckDone(", "recheckSummon("))
    constant, = [line for line in flow.splitlines() if line.startswith("const EMPTY_RECEIPTS_ROOT = ")]
    harness = (HERE / "capture.mjs").read_text()
    base = (ROOT / "webapp/src").as_uri()
    harness = harness.replace("// RECEIPT CONSTANT", constant)
    harness = harness.replace('from "./', f'from "{base}/')
    (work / "drive.mjs").write_text(harness.replace("  // EXTRACTED", functions))
    subprocess.run(["node", "drive.mjs"], cwd=work, check=True)
    subprocess.run(["node", HERE / "batch.mjs"], cwd=work, check=True)
    for name in ("DisplayRows.lean", "BatchRows.lean"):
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"Changed confirmation results in {name}")


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
