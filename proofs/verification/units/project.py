"""Require stable amount handling and compare actual browser and Rust buffers."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "webapp/src/chain.mjs": "0883e79e3e99020c510a07f83cbc58ae1d0afa266e8cba1cba24843c32663399",
    "webapp/src/flow.mjs": "77ea59ee6ec33aead68a3a4a2d4373505895a7de70798adde31b27ed36af15f7",
    "webapp/src/wasm.mjs": "acfb3f99364878b12ed1c80a9835d222f3e48363d0669d2c374c1eb072fe9daf",
    "webapp/src/bytes.mjs": "5c21744ded5b273400e76e8eab85b14e3599ace28ef9461ceddc7998f9d1744d",
    "webapp/wasm/src/lib.rs": "89bb884d95496e0594447528a23b79405be974eb73ac3b597065042cbb098ee2",
    "client/src/account.rs": "1a293d78457206a2977cfd20b558971b174dc5fa6c506765fe20adb87b151227",
    "client/src/commit.rs": "c991cec46833ec008739aa9ff03dc1fed3eb96e994723f87ea95a7e12447bb6b",
}


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


def project(work):
    files = {}
    for name, digest in PINS.items():
        data = (HERE.parents[2] / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"Review amount mapping for {name}")
        files[name] = data.decode()
    work.mkdir()
    subprocess.run(["node", HERE / "project.mjs", work], check=True)
    for name in ("UnitsConfig.lean", "UnitRows.lean"):
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"Changed unit constants or outputs in {name}")

    client = files["client/src/commit.rs"]
    wasm = files["webapp/wasm/src/lib.rs"]
    account = files["client/src/account.rs"]
    # Keep the actual account and value readers. Omit unrelated functions
    # and the leaf-record method, which depends on other client types.
    sections = [
        "use core::fmt;",
        between(client, "pub const V_MAX:", "/// The optional rule of a commitment"),
        between(account, "/// One entry of an EIP-2930 access list.", "impl AccountTx {"),
        between(wasm, "struct Input<'a>", "    fn leaf_records(") + "}\n",
        between(wasm, "fn amount(word:", "fn key(text:"),
        between(wasm, "fn wide(word:", "\n}\n\n") + "\n}\n",
        between(wasm, "fn word_of(v:", "\n}\n\n") + "\n}\n",
        between(wasm, "fn account_fields(", "fn account_tx("),
        (HERE / "client.rs").read_text(),
    ]
    (work / "comparison.rs").write_text("\n".join(sections))
    subprocess.run(["rustc", "--edition=2024", "-C", "overflow-checks=yes",
                    "-Dwarnings", "comparison.rs", "-o", "comparison"], cwd=work, check=True)
    subprocess.run([work / "comparison"], cwd=work, check=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
