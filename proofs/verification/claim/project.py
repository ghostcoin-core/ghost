"""Check native spend choices and the browser save and claim controls."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "client/src/spend.rs": "866af97d169d2bc525d7010e0dc9b68234b2ee7a22a37d39fd5c4deca5daffa0",
    "client/src/reveal.rs": "873843d9e86271827bf6ff51ed151f9d5f37679bf8a09c766c5215a0d67ac867",
    "client/src/restore.rs": "465cf4b427556ad69a02fea020aded8e480c83bb4a01e2bf585ba4876db0ef7f",
    "client/src/derive.rs": "7d8e5bdf68fa3c017918daf9d5f8d88c19cfbff7bf9e2218c26fe32873dba670",
    "webapp/src/flow.mjs": "0a810d61e44ed1aa09bf8688b3dbf61be419a983fd732d3ab9cc3ac6bf8985be",
    "webapp/src/bytes.mjs": "5c21744ded5b273400e76e8eab85b14e3599ace28ef9461ceddc7998f9d1744d",
    "webapp/src/chain.mjs": "0883e79e3e99020c510a07f83cbc58ae1d0afa266e8cba1cba24843c32663399",
    "webapp/src/wasm.mjs": "acfb3f99364878b12ed1c80a9835d222f3e48363d0669d2c374c1eb072fe9daf",
    "webapp/wasm/src/lib.rs": "89bb884d95496e0594447528a23b79405be974eb73ac3b597065042cbb098ee2",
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
