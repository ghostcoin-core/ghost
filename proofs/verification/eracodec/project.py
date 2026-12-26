"""Project the selected Era1 and Snappy readers and collect iterator traces."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ERA = Path("internal/era")
PINS = {
    "interval_test.go": "2b62ba839ab9fb5ab178afbcbab5bf82c16e6f8e4908ca1bf67a79d92b120223",
    "iterator.go": "0baa107612eaaab13f0d809eb554e28538147d208c823d8f680f1a5367656b80",
    "era.go": "b19a6d5dae43dffea65417ae134d3729dd160d86e4d0d8a65507d75fdf290777",
    "e2store/e2store.go": "404001ef9224d6c6b6527607ce347ad63876eb54c5d93a1808d52ce3598312b0",
    "builder.go": "292134903e1edb73666553af5a0a60c9ac8b4014b64c37631144c399f230145e",
    "iterator_reuse_test.go": "0a14501a2065d47a14ea59ff9e5e9d45b7a352634d9ecc1bb089714e248ba906",
}
SNAPPY = {
    "decode.go": "eebff83e4ab463713bb79b4d9f35c0212e72b9e1e02b18fb1632b412d4c8c192",
    "snappy.go": "6fb3bc0c2c735aa29e587a64139267fb9cb3e1f947c88c2182f2998ebb2d3e5e",
}


def pins(base, required):
    for name, digest in required.items():
        if sha256((base / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the Era1 mapping for {name}")


def compare(path):
    if path.read_bytes() != (HERE / path.name).read_bytes():
        raise SystemExit(f"Review generated {path.name}")


def controls(files, work, projector, scratch):
    # Direct Go edits in temporary copies. The module cache, the selected
    # node, and the primary projection remain untouched.
    unsupported = (
        ("iterator.go", "!it.e.m.contains(it.next)", "it.e.m.start+it.e.m.count <= it.next"),
        ("era.go", "!e.m.contains(n)", "e.m.contains(n)"),
        ("era.go", "m.length < 24", "m.length < 16"),
        ("era.go", "b[:8], m.length-8", "b[:8], m.length-16"),
        ("era.go", "m.length-16-int64(m.count*8)", "m.length-24-int64(m.count*8)"),
        ("era.go", "m.start = binary.LittleEndian", "m.start = binary.BigEndian"),
        ("era.go", "return openOwned(f)", "return From(f)"),
        ("era.go", "m, err := readMetadata(f)", "defer f.Close()\n\tm, err := readMetadata(f)"),
        ("era.go", "\t\tf.Close()\n", ""),
        ("era.go", "e.readOffset(num)", "e.readOffset(num + 1)"),
        ("era.go", "int64(n-e.m.start) * 8", "int64(n-e.m.start) * 4"),
        ("era.go", "blockIndexRecordOffset + 16", "blockIndexRecordOffset + 8"),
        ("era.go", "e.buf[:], offOffset", "e.buf[:], offOffset + 1"),
        ("era.go", "return blockIndexRecordOffset + relative", "return blockIndexRecordOffset - relative"),
        ("iterator.go", "r.advance(r.Header, r.Body, r.Receipts)", "r.advance(r.Body, r.Header, r.Receipts)"),
        ("iterator.go", "next: e.m.start", "next: 0"),
        ("iterator.go", "it.err = nil", "it.err = io.EOF"),
        ("iterator.go", "it.e.readOffset(it.next)", "it.e.readOffset(it.next + 1)"),
        ("iterator.go", "it.clear()\n\t\tit.err = err", "it.err = err"),
        ("iterator.go", "TypeCompressedBody, off, body", "TypeCompressedBody, off, header"),
        ("iterator.go", "TypeCompressedReceipts, off, receipts", "TypeCompressedReceipts, off, body"),
        ("iterator.go", "it.Header = nil", "it.Header = it.Body"),
        ("iterator.go", "it.TotalDifficulty = nil", "it.TotalDifficulty = it.Header"),
        ("iterator.go", "rlp.Decode(it.inner.Body, &body)", "rlp.Decode(it.inner.Header, &body)"),
        ("iterator.go", "r, err := it.Receipts()", "r, err := it.Block()"),
        ("iterator.go", "io.ReadAll(it.inner.TotalDifficulty)", "io.ReadAll(it.inner.Body)"),
        ("era.go", "reader.Reset(r)", "reader.Reset(previous)"),
        ("era.go", "return snappy.NewReader(r)", "return snappy.NewReader(previous)"),
        ("era.go", "e.ReaderAt(expectedType, off)", "e.ReaderAt(expectedType, off+1)"),
        ("e2store.go", "off+headerSize, int64(length)", "off+headerSize+1, int64(length)"),
        ("e2store.go", "typ != expectedType", "typ == expectedType"),
        ("decode.go", "decoded: make([]byte, maxBlockSize)", "decoded: make([]byte, maxBlockSize-1)"),
    )
    supported = (
        ("typed", "iterator.go", "r.advance(r.Header, r.Body, r.Receipts)", "r.advance(nil, nil, nil)"),
        ("raw", "iterator.go", "it.advance(nil, nil, nil)", "it.advance(it.Header, it.Body, it.Receipts)"),
        ("source", "decode.go", "r.r = reader", "r.r = r.r"),
        ("failure", "decode.go", "r.err = nil", "r.err = io.EOF"),
        ("lo", "decode.go", "r.i = 0", "r.i = 1"),
        ("hi", "decode.go", "\tr.j = 0\n", "\tr.j = 1\n"),
        ("header", "decode.go", "r.readHeader = false", "r.readHeader = true"),
        ("decoded", "snappy.go", "maxBlockSize = 65536", "maxBlockSize = 32768"),
        ("size", "e2store.go", "headerSize     = 8", "headerSize     = 7"),
        ("tags", "iterator.go", "TypeCompressedBody, off, body", "TypeCompressedReceipts, off, body"),
        ("offset", "iterator.go", "off += n", "off -= n", 3),
        ("limit", "era.go", "MaxEra1Size = 8192", "MaxEra1Size = 8191"),
        ("empty", "era.go", "m.count == 0", "m.count == 1"),
        ("missing", "era.go", "m.count > uint64((m.length", "m.count >= uint64((m.length"),
        ("height", "era.go", "m.count-1 > math.MaxUint64", "m.count-1 >= math.MaxUint64"),
        ("lower", "era.go", "n >= m.start", "n > m.start"),
        ("end", "era.go", "n-m.start < m.count", "n-m.start <= m.count"),
        ("before", "era.go", "relative < -blockIndexRecordOffset", "relative <= -blockIndexRecordOffset"),
        ("after", "era.go", "relative > -8", "relative >= -8"),
        ("close", "era.go", "if err != nil {\n\t\tf.Close()", "if err == nil {\n\t\tf.Close()"),
        ("index", "iterator.go", "it.err = err\n\t\treturn false", "it.err = err\n\t\treturn true"),
        ("field", "iterator.go", "it.clear()\n\t\treturn true", "it.clear()\n\t\treturn false", 4),
        ("increment", "iterator.go", "it.next += 1", "it.next += 2"),
        ("success", "iterator.go", "it.next += 1\n\treturn true", "it.next += 1\n\treturn false"),
        ("number", "iterator.go", "next - 1", "next - 2", 2),
        ("eof", "iterator.go", "it.err == io.EOF", "it.err != io.EOF"),
    )
    sources = {p.name: p.read_text() for p in files}
    for name, source in sources.items():
        (scratch / name).write_text(source)

    def change(name, old, new, count=1):
        source = sources[name]
        if source.count(old) != count:
            raise SystemExit(f"Review source control {old!r}")
        (scratch / name).write_text(source.replace(old, new))
        result = subprocess.run([projector, *sources], cwd=scratch, capture_output=True, text=True)
        (scratch / name).write_text(source)
        return result

    for edit in unsupported:
        result = change(*edit)
        if result.returncode != 1 or not result.stderr.startswith("unsupported Era reader AST:"):
            raise SystemExit(f"Expected rejection of {edit!r}\n{result.stderr}")
    for label, *edit in supported:
        result = change(*edit)
        if result.returncode != 0:
            raise SystemExit(result.stderr)
        dest = work / label / "CodecLayout.lean"
        dest.parent.mkdir(exist_ok=True)
        dest.write_text(result.stdout)
    print(f"Rejected {len(unsupported)} source edits and translated {len(supported)} controls.")


def project(node, work):
    src = node / ERA
    pins(src, PINS)
    snappy = Path(subprocess.check_output([
        "go", "list", "-mod=readonly", "-f", "{{.Dir}}", "github.com/golang/snappy",
    ], cwd=node, text=True).strip())
    pins(snappy, SNAPPY)
    files = (src / "iterator.go", src / "era.go", src / "e2store/e2store.go",
             snappy / "decode.go", snappy / "snappy.go")
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as temp:
        scratch = Path(temp)
        projector = scratch / "project"
        subprocess.run(["go", "build", "-o", projector, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "CodecLayout.lean"
        with layout.open("wb") as out:
            subprocess.run([projector, *files], stdout=out, check=True)
        compare(layout)
        controls(files, work, projector, scratch)

    test = src / "zz_record_test.go"
    if test.exists():
        raise SystemExit("Era1 test overlay target already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(test): str(HERE / "record_test.go")}}))
    rows = work / "CodecRows.lean"
    tests = ("TestEraRecord", "TestIteratorDecodedEntries", "TestIteratorResetsPrivateStreams",
             "TestRawIteratorRetainedStreams", "TestIteratorReadRetry", "TestEraLastHeight",
             "TestEraIndexCapacity", "TestEraMetadataBounds", "TestEraRelativeOffsets", "TestEraFileOwnership")
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=2m", "-overlay", overlay,
        "-v", "-run", "^(" + "|".join(tests) + ")$", "./internal/era",
    ], cwd=node, env={**os.environ, "GHOST_ERA_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in tests:
        if result.stdout.count(f"--- PASS: {name} (") != 1:
            raise SystemExit(f"Expected exactly one run of {name}")
    compare(rows)


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
