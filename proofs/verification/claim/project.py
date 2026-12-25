"""Check native spend choices and the browser save and claim controls."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "client/src/spend.rs": "866af97d169d2bc525d7010e0dc9b68234b2ee7a22a37d39fd5c4deca5daffa0",
    "client/src/reveal.rs": "d0a575148e414d17bb7938e463deff884a9e2dfef5c22df9515eaa0f471a00bb",
    "client/src/restore.rs": "3dc5b8ec82fd377e1fa22dc33d3fa9de789f7953bc47f925f1fec5b11706c0ef",
    "client/src/derive.rs": "7d8e5bdf68fa3c017918daf9d5f8d88c19cfbff7bf9e2218c26fe32873dba670",
    "webapp/src/flow.mjs": "0cf3c66b008d4a9f43001c670a8feea7d3424d7b2ea6d6fc351f8fb3cbdf8c0c",
    "webapp/src/bytes.mjs": "5c21744ded5b273400e76e8eab85b14e3599ace28ef9461ceddc7998f9d1744d",
    "webapp/src/chain.mjs": "0883e79e3e99020c510a07f83cbc58ae1d0afa266e8cba1cba24843c32663399",
    "webapp/src/wasm.mjs": "6cc12ef4bcd2cf55f1babf2bffa5ed317d6a8f20a068c83dc69deb0a7f24f989",
    "webapp/wasm/src/lib.rs": "a0b4761c3154fd23511fb75c4554c74a092a6b084c9bd2b7b0924d1214ada693",
}


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


def project(work):
    files = {}
    for name, digest in PINS.items():
        data = (ROOT / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"Review claim mapping for {name}")
        files[name] = data.decode()
    work.mkdir()
    logic = between(files["client/src/spend.rs"], "        if fee > max_fee {",
                    "        let (_, input) = self")
    next_number = between(files["client/src/restore.rs"], "    pub fn next_number(",
                          "\n    }\n") + "\n    }"
    rust = (HERE / "choices.rs").read_text()
    rust = rust.replace("    // INSERT LOGIC", logic).replace("    // INSERT NEXT", next_number)
    (work / "choices.rs").write_text(rust)
    subprocess.run(["rustc", "--edition=2021", "choices.rs", "-o", "choices"], cwd=work, check=True)
    subprocess.run([work / "choices"], cwd=work, check=True)
    reveal = between(files["webapp/src/flow.mjs"], "  async function revealArgs(",
                     "\n  }\n") + "\n  }\n"
    driver = (HERE / "capture.mjs").read_text().replace("// INSERT REVEAL", reveal)
    driver = driver.replace("../../../webapp/", (ROOT / "webapp").as_uri() + "/")
    (work / "drive.mjs").write_text(driver)
    subprocess.run(["node", "drive.mjs"], cwd=work, check=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
