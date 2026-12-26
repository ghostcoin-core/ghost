"""Project the sorted index reader from the checked node revision."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DIR = "core/ghosttree/"
PINS = {
    "sortedwitness.go": "fc7d22507b393a43c4880db61f96a74dcccae3b556f9de9692e3e63719aa983a",
    "indexedset.go": "ef721ea46ed4b249c2b59f8f2fb54c4436db50bb9e89787eea2baad6b9fa632a",
    "tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "lookup.go": "aabeee3101f4a43bd398147395cc05bc9d8fca862e240340ebac99dbbff64fcd",
    "markerset.go": "7327603487eb91d73ba91b8a0ed6d7d48eb0f1bd2cbecfa6ef3586e49a440aec",
    "sortedwitness_layout_test.go": "1e5a0fa5372e293b7f1938d339194247d81f6714ef81f2f77e526fd5e6a7b936",
    "sortedwitness_test.go": "0d1d8bbd4ddfb62c0b3e83e4cf603bf98b0059144c86ece45df1117aac2ccbe1",
    "tree_test.go": "81626494230eed0fa93cd6838d1c773147fe9309501e6ba3236327a53406c38f",
}


def compare(path):
    if path.read_bytes() != (HERE / path.name).read_bytes():
        raise SystemExit(f"Review the projected sorted reader in {path.name}")


def controls(src, work, extractor, scratch):
    # Feed temporary Go edits directly to the projector, after all pin checks.
    unsupported = (
        ("uint64(len(leaves)) >= sortedLimit", "uint64(len(leaves)) > sortedLimit"),
        ("uint64(len(leaves)) >= limit", "uint64(len(leaves)) > limit"),
        ("dup := seen[pos]; dup", "dup := seen[pos]; !dup"),
        ("seen[pos] = struct{}{}", "seen[0] = struct{}{}"),
        ("l.key[:]) >= 0", "l.key[:]) > 0"),
        ("positions = append(positions, pos)", "positions = append(positions, 0)"),
        ("l.nextIndex >= count", "l.nextIndex > count"),
        ("uint64(len(leaves)) != count", "uint64(len(leaves)) > count"),
        ("if densePositions(positions)", "if !densePositions(positions)"),
        ("if _, done := up[p]; done", "if _, done := up[p]; !done"),
        ("levels[0][positions[i]] = sp.hashLeaf(l)", "levels[0][uint64(i)] = sp.hashLeaf(l)"),
        ("return sp.defaultNode(level, i)", "return sp.defaultNode(level, 0)"),
        ("levels[level+1] = up", "levels[level] = up"),
        ("nodeAt(MarkerSetDepth, 0)", "nodeAt(MarkerSetDepth, 1)"),
        ("witnesses[i], keys[i]", "witnesses[i], keys[0]"),
        ("byte(v >> 32), byte(v >> 24)", "byte(v >> 24), byte(v >> 32)"),
    )
    payload = "w = append(w, sp.fields(l)...)"
    index = "w = append(w, index5(positions[i])...)"
    supported = (
        ("depth", "const MarkerSetDepth = 40", "const MarkerSetDepth = 39"),
        ("outside", "pos >= uint64(len(positions))", "pos > uint64(len(positions))"),
        ("row", "i < uint64(len(levels[level]))", "i <= uint64(len(levels[level]))"),
        ("width", "(len(row)+1)/2", "len(row)/2"),
        ("left", "row[2*i]", "row[2*i+1]"),
        ("right", "uint64(2*i+1)", "uint64(2*i)"),
        ("parent", "p := i >> 1", "p := i >> 2"),
        ("first", "p<<1),", "p<<2),"),
        ("second", "p<<1|1", "p<<1|2"),
        ("sibling", "p^1", "p^2"),
        ("step", "p >>= 1", "p >>= 2"),
        ("match", "stored != root", "stored == root"),
        ("bytes", payload + "\n\t\t" + index, index + "\n\t\t" + payload),
    )
    files = ["sortedwitness.go", "indexedset.go"]
    originals = {name: (src / name).read_text() for name in files}
    for name, source in originals.items():
        (scratch / name).write_text(source)

    def mutations(old, new):
        for name, source in originals.items():
            start = 0
            while (i := source.find(old, start)) != -1:
                (scratch / name).write_text(source[:i] + new + source[i + len(old):])
                result = subprocess.run([extractor, *files], cwd=scratch, capture_output=True,
                                        text=True)
                (scratch / name).write_text(source)
                yield result
                start = i + len(old)

    rejected = 0
    for old, new in unsupported:
        results = list(mutations(old, new))
        if len(results) not in (1, 2):
            raise SystemExit(f"Review control {old!r}")
        for result in results:
            if result.returncode != 1 or not result.stderr.startswith("unsupported witness AST:"):
                raise SystemExit(f"Expected rejection of {new!r}.\n{result.stderr}")
            rejected += 1
    for label, old, new in supported:
        result, = mutations(old, new)
        if result.returncode != 0:
            raise SystemExit(result.stderr)
        dest = work / label / "SortedLayout.lean"
        dest.parent.mkdir(exist_ok=True)
        dest.write_text(result.stdout)
    print(f"Rejected {rejected} source edits and translated {len(supported)} controls.")


def project(node, work):
    src = node / DIR
    for name, digest in PINS.items():
        if sha256((src / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the sorted index mapping for {DIR}{name}")
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as temp:
        scratch = Path(temp)
        extractor = scratch / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "SortedLayout.lean"
        with layout.open("wb") as out:
            subprocess.run([extractor, src / "sortedwitness.go", src / "indexedset.go"],
                           stdout=out, check=True)
        compare(layout)
        controls(src, work, extractor, scratch)

    test = src / "zz_sorted_rows_test.go"
    if test.exists():
        raise SystemExit("Sorted reader test overlay target already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(test): str(HERE / "record_test.go")}}))
    rows = work / "SortedRows.lean"
    tests = ("TestSortedWitnessLayout", "TestSortedWitnessLimitAndRoot",
             "TestSortedWitnessesAreTheSetWitnesses", "TestSortedWitnessesOfEmptySets",
             "TestSortedWitnessRows")
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=2m", "-overlay", overlay,
        "-v", "-run", "^(" + "|".join(tests) + ")$", "./core/ghosttree",
    ], cwd=node, env={**os.environ, "GHOST_SORTED_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in tests:
        if result.stdout.count(f"--- PASS: {name} (") != 1:
            raise SystemExit(f"Expected exactly one run of {name}")
    compare(rows)


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
