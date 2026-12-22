"""Compare the display model with the browser payment recheck."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "client/src/restore/paths.rs": "1cb33b9294ad50ffde862c4265d4f4a4c6a6f463e0f983c87ee1fba6af176cb2",
    "client/src/lookup.rs": "0e4912c5ae30dc9f05591c8954a2e7a9b5ebe296b8741ce381fae4eb6ecd381f",
    "webapp/wasm/src/coin_history.rs": "adfbb903641ded0e729d2d95ec92e21dac820e7b3ac011c9a65de191ecc3ffc5",
    "webapp/wasm/src/lib.rs": "a0b4761c3154fd23511fb75c4554c74a092a6b084c9bd2b7b0924d1214ada693",
    "webapp/src/worker-core.mjs": "cf0ec88b2c99d60fd8fdad906cd20680b37376658c64bb9ba591e738e209a711",
    "webapp/src/wasm.mjs": "dbcd012597cf709af6c3e82a3df48ddfcecece6834d11e6a3e84cbbd7c565f02",
    "client/src/restore/edge.rs": "cf6e275f9fded9dad59399d447fade0e7236d0284236d6d3a1c181f9ec0a4b55",
    "client/src/restore.rs": "3dc5b8ec82fd377e1fa22dc33d3fa9de789f7953bc47f925f1fec5b11706c0ef",
    "webapp/src/rpc.mjs": "8436a0b7932c3eb20edeb005d2f1dc539e7c26cf644aa7205fd62535330a2f5d",
    "webapp/src/flow.mjs": "d77dc3c588c0c94acaafbfdeb7964d9eccba92ea62e277dcb2f6a76ef696056b",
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
    if ("pub const MAX_HEADERS: usize = 256;" not in files["client/src/restore/edge.rs"] or
            "export const HEADER_BATCH = 256;" not in files["webapp/src/rpc.mjs"] or
            "0 < xs.length ∧ xs.length ≤ 256" not in (HERE / "CoinHistory.lean").read_text()):
        raise SystemExit("Review the number of ancestors allowed in one recovery request")
    position = files["client/src/lookup.rs"]
    model = (HERE / "CoinStream.lean").read_text()
    if ("const NO_POSITION: u64 = (1 << 40) - 1;" not in position or
            "const TREE_POSITIONS: u64 = 1 << 32;" not in position or
            "const MAX_TREE_LEAVES: u64 = 1 << 32;" not in files["client/src/restore.rs"] or
            "const LEAVES_PER_TREE = 2 ** 32;" not in files["webapp/src/flow.mjs"] or
            "c.count < 2^32 ∧ leafIndex a < 2^40 - 1" not in model):
        raise SystemExit("Review the last usable coin position and the tree capacity")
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
