"""Stage the native receipt reader with shared RLP prefix and integer proofs."""

from hashlib import sha256
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
HEADER = HERE.parent / "headerparse"


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(text):
    return sha256(text.encode()).hexdigest()


def section(src, start, end):
    a = src.index(start)
    return src[a:src.index(end, a)]


def line(src, start):
    return section(src, start, "\n") + "\n"


def source():
    c, note, receipts = ((CLIENT / (file + ".rs")).read_text() for file in ("commit", "note", "receipts"))
    native = [
        line(c, "pub const SALT_BYTES:"),
        *(line(note, "pub const " + name + ":") for name in (
            "NOTE_V2_PLAINTEXT_BYTES", "CAPSULE_BYTES", "NOTE_PLAINTEXT_BYTES",
            "NOTE_NONCE_BYTES", "NOTE_TAG_BYTES", "NOTE_BYTES", "REVEAL_NOTE_BYTES")),
        section(note, "pub fn pad_reveal_note(", "/// The 156-byte reveal note inside"),
        section(receipts, "pub const COIN_TREE_ACCOUNT:", "/// The root of an empty trie"),
        section(receipts, "const BLOOM_BYTES:", "impl fmt::Display for ReceiptError"),
        section(receipts, "pub fn check_block_receipts<", "/// Emit only the data records"),
        section(receipts, "pub(crate) fn read_receipt<", "pub(crate) mod state;"),
        "pub(crate) mod rlp {\n",
        receipts[receipts.index("    pub struct Reader<"):],
    ]
    # Instantiate their prefix guards from receipt syntax. The proof files
    # are unchanged. A separate native header build is unnecessary.
    parts = {f"{name}.lean": (HEADER / f"{name}.lean").read_text()
             for name in ("HeaderTypes", "HeaderInteger", "HeaderPrefix")}
    return {**parts, "native.rs": "".join(native)}


def source_digest(parts):
    return digest("".join(f"{name}\0{text}\0" for name, text in sorted(parts.items())))


def stage(work, parts):
    work.mkdir()
    for name, content in parts.items():
        (work / name).write_text(content)
    shutil.copyfile(HERE / "driver.rs", work / "main.rs")


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout


def extractor(work):
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "receipt-read"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "receipt-read"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return root / "target/debug/receipt-read"


controls = runpy.run_path(str(HERE / "controls.py"))
CHANGES = controls["CHANGES"]
RESIDUAL = controls["RESIDUAL"]
COMPILED = controls["COMPILED"]
FORMS = ("ExtractedHeader.lean", "ExtractedRead.lean", "ExtractedFields.lean")
SOURCE = "38ecb64407c197f65a0c9f1105cc63156499a80d9be995e9623e5bd0ea344039"
PINS = {
    "go.txt": "f72c99d0c2b72a2a0c4da2d0d517f425847f53d5dbfb43ca3e2e48fd81c96aed",
    "summary.txt": "86f097211e0e8134b55b76f07e73871d9dac1098bc94720d7caed39ab654cd24",
    "ExtractedFields.lean": "7fb97dfa824836ddbfb96679134240e8cc276b63b52723e77e26ab78fe25e9fb",
    "ExtractedHeader.lean": "ba30f83b9169c3b8330a1d10b136bf3979ec8aeda68a0da96d43f6b7419820b2",
    "ExtractedRead.lean": "6d6b39d88a522a31bfb21b357021cf37f9deabab7fc1329f4e74f9b20009798f",
    "ObservedRead.lean": "5740222a85dac4770e6dda20eb03386dfb43a2e228cff820d07f5ca88cc13845",
}


def load(work, filename):
    return (work / filename).read_text()


def pinned(work, filename):
    text = load(work, filename)
    require(digest(text) == PINS[filename], f"Review changed receipt reader result for {filename}")
    return text


def changed(text, old, new, count=1):
    require(text.count(old) == count, f"Review occurrence of {old}")
    return text.replace(old, new)


def observe(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    text = run(work, work / "observe")
    (work / "ObservedRead.lean").write_text(text)


def variants(work, parts, tool=None):
    # The same comparison runs after staging and immediately before Lean.
    # The controls never change the supplied node, client or shared proofs.
    base = {name: pinned(work, name) for name in FORMS}
    native = parts["native.rs"]
    for label, filename, before, after, *expected in (
            *CHANGES, *((name, None, old, new) for name, old, new in RESIDUAL)):
        sub = work / label
        altered = changed(native, before, after, 2 if label == "Marker" else 1)
        if tool:
            stage(sub, {"native.rs": altered})
            run(sub, tool)
        require(load(sub, "native.rs") == altered, f"{label} source disagrees")
        want = dict(base)
        if filename:
            want[filename] = changed(want[filename], expected[0], expected[1])
        else:
            require(source_digest({**parts, "native.rs": altered}) != SOURCE, f"Missed syntax change {label}")
        for name, text in want.items():
            require(load(sub, name) == text, f"Review {label} translation in {name}")

        if label in COMPILED or label == "Inline":
            if tool:
                shutil.copyfile(work / "go.txt", sub / "go.txt")
                observe(sub)
            require(load(sub, "go.txt") == load(work, "go.txt"), f"Different {label} input")
            require(load(sub, "main.rs") == load(work, "main.rs"), f"Different {label} driver")
            same = load(sub, "ObservedRead.lean") == load(work, "ObservedRead.lean")
            # One inline slot forces an earlier spill but preserves the sequence.
            require(same == (label == "Inline"), f"Unexpected compiled observation for {label}")


def project(node, work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review changed receipt source or shared prefix results")
    stage(work, parts)
    tool = extractor(work)
    run(work, tool)
    for name in FORMS:
        pinned(work, name)
    print("Projected RLP and receipt guards and fixed field reads.", flush=True)

    shutil.copyfile(HERE / "fixtures.go", work / "fixtures.go")
    env = {**os.environ, "GOPROXY": "off", "GOTOOLCHAIN": "local"}
    fixtures = subprocess.run(["go", "run", "-mod=readonly", "-p=1", work / "fixtures.go"],
                              cwd=node, env=env, check=True, text=True, stdout=subprocess.PIPE)
    (work / "go.txt").write_text(fixtures.stdout)
    pinned(work, "go.txt")
    observe(work)
    pinned(work, "summary.txt")
    pinned(work, "ObservedRead.lean")
    print("Compared 47 single receipts and three ordered blocks using the native reader.", flush=True)

    variants(work, parts, tool)
    print(f"Checked {len(CHANGES)} translated rules, {len(RESIDUAL)} residual changes, "
          f"{len(COMPILED)} compiled changes and a one-slot replay.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: project.py NODE WORK")
    project(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
