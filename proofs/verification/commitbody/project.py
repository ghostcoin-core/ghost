"""Project ordinary salted commitments from the client and node into Lean."""

from base64 import b64encode
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"


def section(src, start, end):
    a = src.index(start)
    return src[a:src.index(end, a)]


def line(src, start):
    return section(src, start, "\n") + "\n"


def shared():
    def lean(file):
        return (HERE.parent / (file + ".lean")).read_text()

    # Compile the original Deposit definitions and theorems without the
    # unrelated spend verifier or evaluator. Keep the original namespaces.
    wire = lean("NodeWire")
    deposit = lean("Deposit")
    parts = [
        "namespace Ghost",
        line(lean("Conservation"), "abbrev Word :="),
        section(lean("Conservation"), "def readBE ", "def amount "),
        "namespace Opening",
        section(lean("Opening"), "abbrev Bytes", "def word ("),
        section(lean("Retained"), "inductive Kind", "def plan "),
        *(line(wire, f"def {key} :") for key in (
            "sizeNote", "nodeReserve", "commitEntry", "dataEntry", "saltWidth", "lookupWidth",
            "nodeCoinTag", "nodeDataTag", "nodeCoinKind", "nodeDataKind", "commitVersion")),
        section(lean("Leaf"), "def vector", "theorem vectorEq"),
        section(lean("Leaf"), "def nodeLeaf", "def Input.commitment"),
        section(lean("Change"), "structure Location", "def Location.global"),
        line(lean("Receipt"), "def fixed ("),
        line(lean("ReceiptEncoding"), "def rawBytes "),
        section(lean("Opening"), "theorem readEqual ", "-- Public destination"),
        section(lean("Identity"), "theorem vectorInjective", "def Input.fp "),
        section(deposit, "structure Deposit", "def Deposit.emitter"),
        section(deposit, "def Deposit.logAmount", "-- Receipt equality"),
        "end Opening\nend Ghost",
        *(f"#print axioms Ghost.Opening.{name}" for name in (
            "readEqual", "vectorInjective", "wordRoundTrip", "sameAmount", "depositSizes", "depositEntry", "sameArray", "payloadUnique",
            "receiptSizeOfDeposit")),
    ]
    return "\n\n".join(parts) + "\n"


def item(src, start, end="\n}"):
    return section(src, start, end) + end + "\n"


def rust_sources():
    def rust(name):
        return (CLIENT / (name + ".rs")).read_text()

    c, note, lookup, tags = map(rust, ("commit", "note", "lookup", "hash"))
    coin, data, funding = map(rust, ("coin", "data", "data/funding"))
    common = [
        "use std::fmt;\n",
        *(line(note, "pub const " + name + ":") for name in (
            "NOTE_V2_PLAINTEXT_BYTES", "CAPSULE_BYTES", "NOTE_PLAINTEXT_BYTES",
            "NOTE_NONCE_BYTES", "NOTE_TAG_BYTES", "NOTE_BYTES")),
        line(lookup, "pub const LOOKUP_TAG_BYTES:"), line(lookup, "pub type LookupTag ="),
        line(lookup, "pub const ZERO_TAG:"),
        *(line(tags, f"pub const TAG_{name}_COMMITMENT:") for name in ("COIN", "DATA")),
        section(c, "pub type TypeTag", "    /// A fresh salt:") + "}\n",
        section(c, "pub const V_MAX:", "/// The optional rule of a commitment"),
        section(c, "macro_rules! public_32", "public_32! {\n    /// The one-time marker"),
        item(c, "pub fn salted_coin_commitment("),
        item(c, "pub fn salted_data_commitment("),
        section(c, "pub const SALTED_COMMIT_FORMAT_VERSION:", "/// A coin commitment of a key:"),
        item(coin, "pub const COIN_COMMIT_ENTRY:", "\n];"),
        item(funding, "pub const DATA_COMMIT_ENTRY:", "\n];"),
    ]
    # Keep these callers as syntax. The driver starts at public inputs,
    # outside the key, randomness and note encryption operations.
    prepare = [
        item(coin, "pub fn prepare_coin_commit"),
        item(data, "fn prepare_fingerprint"),
        "impl PreparedCoinCommit {\n", item(coin, "    pub fn value(", "\n    }"),
        item(coin, "    pub fn funding(", "\n    }"), "}\n",
        "impl PreparedDataCommit {\n", item(data, "    pub fn value(", "\n    }"),
        item(funding, "    pub fn funding(", "\n    }"), "}\n",
    ]
    return {"native.rs": "".join(common), "prepare.rs": "".join(prepare), "BodyShared.lean": shared()}


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def digest(text):
    return sha256(text.encode()).hexdigest()


def source_digest(parts):
    return digest("".join(f"{name}\0{text}\0" for name, text in sorted(parts.items())))


def stage(work, parts):
    work.mkdir()
    for name, content in parts.items():
        (work / name).write_text(content)


def run(work, *args):
    return subprocess.run(args, cwd=work, text=True, check=True, stdout=subprocess.PIPE).stdout


def extractor(work):
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "commit-body"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "commit-body"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return root / "target/debug/commit-body"


RESERVE = 250_000_000_000_000_000
MAX = (1 << 96) - 1


def public_cases():
    # Canonical shapes, old widths, short inputs, both version bytes,
    # simultaneous errors and the fixed-width integer boundaries.
    for kind, good in (("coinV2", 1), ("dataV2", RESERVE)):
        for seed in range(8):
            yield kind, seed, good, 0
        for change in range(1, 10):
            yield kind, 0, good, change
        for seed, change in ((3, 0), (4, 0), (5, 0), (5, 1)):
            yield kind, seed, 0, change
        for value in (None, -1, 0, MAX + 1, (1 << 256) - 1, 1 << 256):
            yield kind, 0, value, 0
    for v in ((1 << 64) + 3, MAX - 1, MAX):
        yield "coinV2", 7, v, 0
    for v in (RESERVE - 1, RESERVE + 1):
        yield "dataV2", 6, v, 0


def variants(wire):
    return (wire, b"\x00\x02" + wire[2:], b"\x01" + wire[1:], wire[:0], wire[:1],
            wire[:206], wire[:414], wire[:430], wire[:-1], wire + b"\x00")


def transcript(name, *parts):
    tag = f"ghost/{name}-commitment/v1".encode()
    return bytes([len(tag)]) + tag + b"".join(parts)


def rust_bytes(native):
    result, amounts = {}, []
    for row in native.splitlines():
        label, index, *xs = row.split()
        seed = int(index)
        if label == "body":
            fp, salt, note, tag, payload, read, data = map(bytes.fromhex, xs)
            require(payload == b"\x00\x03" + fp + salt + note + tag and read == note, "Rust framing")
            require(data == transcript("data", b"\x02\x02", RESERVE.to_bytes(32, "big"), fp), "Data operands")
            result[seed] = (fp, salt, note, tag, payload)
        else:
            value, reserve, word, coin = xs
            v = int(value)
            require(label == "value" and reserve == str(v == RESERVE).lower(), "Reserve decision")
            if v <= MAX:
                raw = v.to_bytes(32, "big")
                expected = transcript("coin", b"\x02\x01", result[seed][0], raw)
                require(bytes.fromhex(word) == raw and bytes.fromhex(coin) == expected, "Coin operands")
            else:
                require((word, coin) == ("-", "-"), "Amount bound")
            if seed == 0:
                amounts.append((value, reserve, word))
    require(len(result) == 8 and len(amounts) == 10, "Incomplete Rust examples")
    return result, amounts


def case_json(samples):
    rows = []
    for kind, seed, value, change in public_cases():
        values = samples[seed]
        keys = ("Fingerprint", "Salt", "Note", "Tag", "Canonical", "Wire")
        wire = variants(values[-1])[change]
        fields = dict(zip(keys, [b64encode(x).decode() for x in (*values, wire)], strict=True))
        rows.append(dict(Kind=kind, Seed=seed, Value="nil" if value is None else str(value), Change=change, **fields))
    return json.dumps(rows) + "\n"


def overlay_files():
    for unit, name in (("core", "state"), ("core/txpool", "pool")):
        for source in ("rows", name):
            template = (HERE / f"{source}_test.go").read_text()
            text = template.replace("package core\n", "package " + unit.split("/")[-1] + "\n")
            yield f"{unit}/commit_body_{source}_test.go", f"{name}_{source}_test.go", text


def overlay(node, work):
    entries = {}
    for target_name, filename, text in overlay_files():
        path = work / filename
        path.write_text(text)
        target = node / target_name
        require(not target.exists(), f"Overlay would replace existing {target}")
        entries[str(target)] = str(path)
    file = work / "overlay.json"
    file.write_text(json.dumps({"Replace": entries}))
    return file


def go_test(node, work):
    env = {**os.environ, "COMMIT_BODY_WORK": str(work), "GOPROXY": "off", "GOTOOLCHAIN": "local"}
    subprocess.run(["go", "test", "-mod=readonly", "-p=1", "-count=1", "-overlay", str(overlay(node, work)),
                    "-run", "^TestCommitBody$", "./core", "./core/txpool"], env=env, cwd=node, check=True)
    return [json.loads((work / filename).read_text()) for filename in ("state.json", "pool.json")]


def lean_array(value):
    return "[" + ",".join(str(x) for x in value) + "]"


def observed(samples, amounts, state, pool):
    lines = ["import BodyFixtures", "namespace Ghost.CommitBody", ""]
    names = []

    def theorem(name, propositions):
        names.append(name)
        lines.append("theorem " + name + " :\n    " + " ∧\n    ".join(propositions) + " := by decide\n")

    for seed, (*_, raw) in samples.items():
        # Compare the complete native wire, including a ramp that traverses
        # every byte value, with the symbolic copy plan for this input.
        theorem(f"nativeBody{seed}", [f"rustPayload (publicParts {seed}) = {lean_array(raw)}"])
    for i, (value, reserve, word) in enumerate(amounts):
        props = [f"rustData {value} = {reserve}", f"rustAmount {value} = {str(word != '-').lower()}"]
        if word != "-":
            props.append(f"rustWord {value} = {lean_array(bytes.fromhex(word))}")
        theorem(f"nativeValue{i}", props)

    readings = []
    for row, result, gate in zip(public_cases(), state, pool, strict=True):
        kind, seed, v, change = row
        amount = "none" if v is None else f"(some ({v}))"
        parse, applied, length = result["Parser"], result["State"], result["Length"]
        require(parse == applied == gate, f"Native body divergence at {row}")
        readings.append(f"observation .{kind} {seed} {change} {amount} = (.{parse},.{gate},.{applied},{length})")
    for i in range(0, len(readings), 5):
        theorem(f"nativeGate{i // 5}", readings[i:i+5])
    lines.extend([f"#print axioms {name}" for name in names])
    return "\n".join(lines) + "\nend Ghost.CommitBody\n"


controls = runpy.run_path(str(HERE / "controls.py"))
CHANGES = controls["CHANGES"]
RESIDUAL = controls["RESIDUAL"]
NODE_SOURCES = (
    "core/ghosttree/history.go", "core/ghosttree/lookup.go", "core/ghosttree/pages.go",
    "params/ghost/privaccounts.go", "core/ghostpriv/ghostpriv.go", "core/ghostpriv/commit.go",
    "core/txpool/validation.go", "core/state_transition.go",
)
SOURCE = "73a265ee766c0ebb8301e7aee08c6a44dad0efc01b2bcb91ad013a9e1d9a64c7"
PINS = {
    "ExtractedGo.lean": "25afb47bcdff994024144e0146418ab62260d7049d33e6007f4756b4412c8960",
    "NodeSyntax.json": "0574fd4a6f7d17813097b59e76cf6ad39e2bcba4c083bac468fedbde80e53789",
    "ExtractedRust.lean": "a0775949ac1d07aa0aa887eaefb34fedaa295a2510f93d87f4701b5b6da4834d",
    "native.txt": "46962a35e50f2d05c8fb51bb5b96b34045e048b2525be3286dfbe883ff6b1949",
    "state.json": "4db729942818433d697a682e6265021ab6808d865d19ee608f94091b49529f93",
    "pool.json": "137d58e8155716b7891a4eee43429892975df3c29b2ee7f556872797c39aa756",
    "ObservedBody.lean": "7d51ed325a0ab53a742e73f24bb25742ad84d88c1816e26a60eba59ef1c41c1a",
}


def load(work, file):
    return (work / file).read_text()


def pinned(work, file):
    text = load(work, file)
    require(digest(text) == PINS[file], f"Review changed commitment projection in {file}")
    return text


def alter(text, original, replacement, count=1):
    require(text.count(original) == count, f"Review occurrence of {original}")
    return text.replace(original, replacement)


def changed_path(root, source):
    return root / ("ExtractedRust.lean" if source.endswith(".rs") else "ExtractedGo.lean")


def check_variants(work):
    for label, file, _, _, before, after, _ in CHANGES:
        baseline = changed_path(work, file).read_text()
        changed = changed_path(work / label, file).read_text()
        require(changed == alter(baseline, before, after), f"Review translated {label} change")
    for label, file, *_ in RESIDUAL:
        variant = work / label
        require(changed_path(work, file).read_text() == changed_path(variant, file).read_text(),
                f"Review residual {label} change")
        if file.endswith(".rs"):
            require(source_digest({**rust_sources(), file: load(variant, file)}) != SOURCE, f"Uncaught {label}")
        else:
            require(digest(load(variant, "NodeSyntax.json")) != PINS["NodeSyntax.json"], f"Uncaught {label}")


def project_variants(node, work, native, rust, go):
    # Never compile or execute a modified client or node. Alter only the
    # input to a projector in the fresh working directory.
    copies = work / "syntax"
    for file in NODE_SOURCES:
        dest = copies / file
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(node / file, dest)
    for label, file, original, replacement, *_ in (*CHANGES, *RESIDUAL):
        variant = work / label
        if file.endswith(".rs"):
            units = {n: s for n, s in native.items() if n.endswith(".rs")}
            units[file] = alter(units[file], original, replacement)
            stage(variant, units)
            text = run(variant, rust)
        else:
            variant.mkdir()
            source = load(copies, file)
            (copies / file).write_text(alter(source, original, replacement, 2 if label == "ZeroF" else 1))
            try:
                text = run(variant, go, copies)
            finally:
                (copies / file).write_text(source)
        changed_path(variant, file).write_text(text)
    check_variants(work)
    print(f"Checked {len(CHANGES)} translated and {len(RESIDUAL)} residual syntax changes.", flush=True)


def project(node, work):
    native = rust_sources()
    require(source_digest(native) == SOURCE, "Review Rust commitment code or shared Lean results")
    stage(work, native)
    go = work / "extract-go"
    shutil.copyfile(HERE / "extract.go", work / "extract.go")
    run(work, "go", "build", "-o", go, "extract.go")
    (work / "ExtractedGo.lean").write_text(run(work, go, node))
    pinned(work, "NodeSyntax.json")
    pinned(work, "ExtractedGo.lean")
    rust = extractor(work)
    (work / "ExtractedRust.lean").write_text(run(work, rust))
    pinned(work, "ExtractedRust.lean")
    print("Projected the salted writer, parser, admission and receipt operands.", flush=True)

    shutil.copyfile(HERE / "driver.rs", work / "main.rs")
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    (work / "native.txt").write_text(run(work, work / "observe"))
    samples, amounts = rust_bytes(pinned(work, "native.txt"))
    (work / "cases.json").write_text(case_json(samples))
    state, pool = go_test(node, work)
    (work / "ObservedBody.lean").write_text(observed(samples, amounts, state, pool))
    for file in ("state.json", "pool.json", "ObservedBody.lean"):
        pinned(work, file)
    print(f"Compared {len(pool)} native admission cases and "
          f"{sum(r['Length'] > 0 for r in state)} receipt readbacks.", flush=True)
    project_variants(node, work, native, rust, go)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: project.py NODE WORK")
    project(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
