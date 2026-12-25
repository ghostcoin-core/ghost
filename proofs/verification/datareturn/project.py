"""Derive restore decisions from the pinned client and compare the results in Lean."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "client/src/restore/data.rs": "732ee98d34c1765a46f9aa6b2e2ce458a327a02c7049be24ed45220fa9547dde",
    "client/src/restore/data/history.rs": "8888ae563cdb2f2350c97d128372a9dc73d9c1283efda876c650f2e921a84f98",
    "client/src/restore/history.rs": "ffb192de9a6061d5a219315f13a44066cce3d96a34c18617905609056ca67eb5",
    "client/src/restore/data/refresh.rs": "392f34c991d879e356e36990bd7e9ea33a726ebe17b32d3e92263afc8d36a2af",
    "client/src/data.rs": "6eea7e43d4f168549ebe1b3800bf3a430380dde109b948a75098483c847d5e8f",
    "client/src/data/reader.rs": "d4ce22f0158882a8bdb0d1b103aec1b5a07fa8d996281d838a3756142a677876",
    "client/src/wipe.rs": "6951247bd71e6b8048d78760e43ab524b5254ff5f8fc76ba3e7309848faa6bb4",
    "client/src/data/backup.rs": "ffc59e78e0a0d4d58b4461e37b63eb109080773de75359383c9630a7a77aa598",
    "client/src/data/copy.rs": "66f305710a91e6a15dfde5603c3ee701570c00b2cdd9eb982f5b7a0c5e01f4c0",
    "client/src/commit.rs": "c991cec46833ec008739aa9ff03dc1fed3eb96e994723f87ea95a7e12447bb6b",
    "client/src/hash.rs": "045c90fe8ed1597777cd6ecbe12d2b926945d34659e14d871bd43a2ca34216ff",
    "client/src/lookup/data_markers.rs": "6edc16fb185cdc3c101d9cfe1254874a1256333f03896908d02550b6fbb4a51f",
    "proofs/src/binding.rs": "718998a651b04bdcec218d2e9672dc3efbbd3215556d331cabc3394d206f4c72",
}


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


def project(work):
    files = {}
    for name, digest in PINS.items():
        data = (ROOT / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"Review the data recovery mapping for {name}")
        files[name] = data.decode()
    work.mkdir()
    copy = files["client/src/data/copy.rs"]
    hashes = files["client/src/hash.rs"]
    wipe = files["client/src/wipe.rs"]
    parts = {
        "WIPE": wipe[wipe.index("use core::"):],
        "TAG": between(hashes, "pub const TAG_CONTENT_FINGERPRINT:", "\n"),
        "PREFIX": between(hashes, "pub(crate) fn update_tagged(", "\nfn tagged<"),
        "READER": between(files["client/src/data/reader.rs"],
                          "const CHUNK:", "\npub(super) fn fingerprint("),
        "NOTE": between(files["client/src/restore/data.rs"],
                        "if note.type_tag != DATA_V2", "        Ok(Some(DataOpening"),
        "COPY": between(copy, "const NONCE:", "\n/// A failure"),
        "SIZE": between(copy, "fn copy_size(", "\nfn buffer("),
        "VISIT": between(files["client/src/restore/history.rs"],
                         "fn visit_blocks<", "\n#[cfg(test)]"),
        "PURPOSE": between(files["client/src/restore/data.rs"],
                           "let purpose = match", "\n            found.push"),
    }
    driver = (HERE / "driver.rs").read_text()
    for name, code in parts.items():
        marker = "// " + name
        if driver.count(marker) != 1:
            raise SystemExit(f"Missing insertion point for {name}")
        driver = driver.replace(marker, code)
    (work / "observe.rs").write_text(driver)
    subprocess.run(["rustc", "--edition=2021", "-Dwarnings", "observe.rs", "-o", "observe"],
                   cwd=work, check=True)
    result = subprocess.run([work / "observe"], cwd=work, stdout=subprocess.PIPE, check=True)
    expected = "a345fb0dcf834e9da603cc006cf690d94496259ebcbc61e514412f0210759b48"
    if sha256(result.stdout).hexdigest() != expected:
        raise SystemExit("Review the 64-bit recovery cases")
    (work / "RecoveryObserved.lean").write_bytes(result.stdout)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
