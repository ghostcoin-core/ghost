"""Compare the verifier's challenge and expiry decisions with its Rust implementation."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "proofs/src/hold.rs": "7f96073691911f27a9349eb5dc435c940861a315315b2a1ede83275f731becca",
    "client/src/data/hold.rs": "3fabedd83114bde84863b8e072c6970921de40c02862848fb33ad0ce783206b0",
    "client/src/header_sample.rs": "b2d0dd0bf94d5d18b45aa3d0582bf623727d79e20b1aaae306a7b244d75c3ced",
    "client/src/tree_state.rs": "328c54b0af7c455cbca3fa31725dd6859894affaaeeb7784b7ed0fae98eebb1a",
    "client/src/seal.rs": "d03c73ff713e3877b1ec5b393dc068ffbcaae213ce327e88dd2b01ced5145191",
    "client/src/data.rs": "6eea7e43d4f168549ebe1b3800bf3a430380dde109b948a75098483c847d5e8f",
}


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


def project(work):
    files = {}
    for name, digest in PINS.items():
        data = (ROOT / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"Review the holding verifier mapping for {name}")
        files[name] = data.decode()
    work.mkdir()
    rust = files["proofs/src/hold.rs"]
    parts = {
        "BOOK": between(rust, "pub struct ChallengeBook {", "\n#[cfg(test)]"),
        "ADMIT": between(rust, "pub fn verify_hold_with_book(", "\n/// Single-pass"),
        "ROOTS": between(files["client/src/header_sample.rs"],
                         "    pub(crate) fn settled_data_roots(", "\n    /// The hash the proof"),
        "SETTLE": between(files["client/src/tree_state.rs"], "pub const SETTLE_DEPTH:", "\n"),
        "CLIENT": between(files["client/src/data/hold.rs"], "    pub fn verify(", "\n}\n"),
    }
    driver = (HERE / "driver.rs").read_text()
    for name, code in parts.items():
        marker = "// " + name
        if driver.count(marker) != 1:
            raise SystemExit(f"Missing insertion point for {name}")
        driver = driver.replace(marker, code)
    (work / "holding.rs").write_text(driver)
    subprocess.run(["rustc", "--edition=2021", "-Dwarnings", "holding.rs", "-o", "holding"],
                   cwd=work, check=True)
    result = subprocess.run([work / "holding"], cwd=work, stdout=subprocess.PIPE, check=True)
    expected = "661a2cac8bf7ae8a56e629e5d7c36655be207faa933cb39c18f785d0c8cdcd41"
    if sha256(result.stdout).hexdigest() != expected:
        raise SystemExit("Review the recorded holding answers")
    (work / "HoldObserved.lean").write_bytes(result.stdout)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
