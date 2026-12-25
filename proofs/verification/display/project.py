"""Compare the display model with the browser payment recheck."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "client/src/tree_state.rs": "328c54b0af7c455cbca3fa31725dd6859894affaaeeb7784b7ed0fae98eebb1a",
    "client/src/restore/paths.rs": "0b4d56df8bae64a6101a985ca6c87d16cda2b9a79be4aaab362dcd926175cb62",
    "client/src/lookup.rs": "a196b56210949b07f8a10afeab9cec50dc6e648fc9890fd087158f0eafb8afa7",
    "webapp/wasm/src/coin_history.rs": "039a8d5917180cdcd4655526ab30c6735c61d7b37357476699f5ed876281c618",
    "webapp/wasm/src/lib.rs": "a0b4761c3154fd23511fb75c4554c74a092a6b084c9bd2b7b0924d1214ada693",
    "webapp/src/worker-core.mjs": "b327965856fd83db9fe76680472549af30658f47e3c679b630b62b8579206ada",
    "webapp/src/wasm.mjs": "6cc12ef4bcd2cf55f1babf2bffa5ed317d6a8f20a068c83dc69deb0a7f24f989",
    "client/src/restore/edge.rs": "cf6e275f9fded9dad59399d447fade0e7236d0284236d6d3a1c181f9ec0a4b55",
    "client/src/restore.rs": "3dc5b8ec82fd377e1fa22dc33d3fa9de789f7953bc47f925f1fec5b11706c0ef",
    "webapp/src/rpc.mjs": "1e816166bc44eff672f7744bbf09313cbb53a581fc94944558b271fa30a07273",
    "webapp/src/flow.mjs": "5d4abea11263761a8f0797aec010efa8dffafb8e60cc2a27ac9dc1b44ff31907",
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
    resume = (HERE / "CoinResume.lean").read_text()
    if ("pub const SETTLE_DEPTH: u64 = 2;" not in files["client/src/tree_state.rs"] or
            "export const SETTLE_DEPTH = 2;" not in files["webapp/src/chain.mjs"] or
            "old_tip.0.checked_sub(SETTLE_DEPTH) != Some(at.0)" not in files["webapp/wasm/src/coin_history.rs"] or
            "boundary.height + 2 = previous.height" not in resume):
        raise SystemExit("Review the saved boundary and the number of blocks checked again")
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
