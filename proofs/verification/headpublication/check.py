"""Check head publication after the sibling publication and storage runs."""

import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
DEPENDENCIES = {
    "publication": "PublicationTypes ReorgEvents PublicationLayout Publication",
    "storage": "StorageTypes StorageLayout Batch Retention BlockStorage Readback",
}
MODULES = (
    "HeadSpec HeadLayout HeadBytes HeadMarkers HeadPhysical HeadRead HeadSchedule HeadBridge "
    "HeadFixtures HeadRows HeadCases"
).split()
REQUIRED = {"Ghost.HeadPublication." + name for name in (
    "fixedWidth roundTrip fixedUnique trim minimalWord minimumNonempty decodeHash wireUnique "
    "distinctRootRows entryOrder entryCount keysBounded transactionFold afterBatch visibleMarkers "
    "visibleTransactions readSources readMarkers canonicalFallback ancientFirst noCallback "
    "readRoot physicalPut rootFrame physicalFold physicalVisibility lookupWritten legacyHash legacyEntry noGenesisLookup readWritten firstMatching "
    "cachedFirst coldHit cacheFillIff pendingOnly missingOnly headRead missingNumber missingBody zeroSentinel "
    "stageLimit earlyExit deleteExit batchExit acknowledgedOrder returnsIff submitIff ackIff "
    "beforePromotion throughHistory noCacheStore cachePrefixes published currentHeads "
    "historyIndependent separateStorage rootStorage retainedContent directTrace noTail ordinaryOrder "
    "publishedReadback observedPhases observedTransactions observedIndex"
).split()}


def dependencies(work):
    for package, modules in DEPENDENCIES.items():
        for name in modules.split():
            src = work.parent / package / f"{name}.lean"
            obj = src.with_suffix(".olean")
            expected = HERE.parent / package / src.name
            require(src.is_file() and obj.is_file() and expected.is_file()
                    and src.read_bytes() == expected.read_bytes(),
                    f"Check the sibling {package} package before head publication, missing or changed {name}")
            shutil.copyfile(obj, work / obj.name)


def invoke(work, *args, expected=0):
    result = subprocess.run([*bridge["LEAN"], *args], cwd=work,
                            env={**os.environ, "LEAN_PATH": str(work)}, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(result.returncode == expected, f"Unexpected result for {args}.\n" + result.stdout)
    return result.stdout


def compile_module(work, name, quiet=False):
    source = f"{name}.lean"
    if name not in ("HeadLayout", "HeadRows"):
        shutil.copyfile(HERE / source, work / source)
    log = invoke(work, "-o", f"{name}.olean", source)
    if not quiet:
        print(log, end="", flush=True)
    return bridge["check_axioms"](log, name)


EXAMPLES = """open Ghost.HeadPublication
def probe : Block := ⟨⟨4,17⟩,[7,8,7]⟩
def prior : Head := ⟨3,13⟩
def initial : Memory := ⟨prior,13,prior,prior,some prior,some prior⟩
def db : Store
  | .header => [11]
  | .snap => [12]
  | .block => [13]
  | .tx _ => fixed 32 3
  | .canonical _ => [15]
  | .root => []
def data : Content := ⟨fun _ => some 7, fun _ _ => some 1, fun _ _ => some 2, fun _ => [7,8,7]⟩
def fresh := install db (pending probe .moved)
def disk : Nat → Option Bytes := fun _ => some []
def legacy : Bytes → Option Nat := fun _ => none
def miss : Content := {data with body := fun _ _ => none}
"""


def false_claims(work):
    claims = [
        "wire .block = wire .header",
        "wire (.canonical 256) = [104,0,0,0,0,0,0,0,1,110]",
        "minimal 0 = [0]",
        "minimal 256 = [0,1]",
        "(entries probe).length = 6",
        "(writeHeadBlock probe {putLimit := some 6}).exit = .returned",
        ".submit ∈ (writeHeadBlock probe {index := .deleteFailed}).actions",
        ".ack ∈ (writeHeadBlock probe {batchFailed := true}).actions",
        ".invalidate ∈ (writeHeadBlock probe {}).actions",
        "(writeHeadBlock probe {index := .invalidated}).exit = .deleteFailed",
        "rootHead (install db (pending probe .invalidated)) = some probe.head",
        "applyActions initial (writeHeadBlock probe {batchFailed := true}).actions ≠ initial",
        "(applyActions initial ((update probe.head .synced).take 5)).block = probe.head",
        "(applyActions initial (writeHeadBlock probe {history := .failed}).actions).block = prior",
        "(applyActions initial (writeHeadBlock probe {}).actions).finalized = some probe.head",
        "readHeaderHash db = readBlockHash db",
        "canonical fresh (fun _ => some [99]) 4 = probe.head.hash",
        "canonical fresh (fun _ => none) 4 = probe.head.hash",
        "readHeadBlock fresh miss = some (1, 2)",
        "readHeadHeader (fun _ => []) data = some 1",
        "txHeight fresh data legacy 8 = some 8",
        "txHeight (fun _ => []) data legacy 7 = some 0",
        "readTransaction fresh data disk legacy 7 = some ⟨17,4,2⟩",
        "lookup (some ⟨13,3,0⟩) (some ⟨17,4,0⟩) none = .found ⟨17,4,0⟩",
        "lookup none none (some false) = .missing",
        "lookup none none none = .indexing",
        "cacheFill (some ⟨13,3,0⟩) (some ⟨17,4,0⟩) = some ⟨17,4,0⟩",
    ]
    src = "import HeadLayout\n" + EXAMPLES
    cases = "".join(f"example : {claim} := by decide\n" for claim in claims)
    (work / "Refuse.lean").write_text(src + cases)
    log = invoke(work, "Refuse.lean", expected=1)
    first = src.count("\n") + 1
    lines = re.findall(r"^Refuse\.lean:(\d+):\d+: error: Tactic .decide. proved that the proposition$",
                       log, re.M)
    require(list(map(int, lines)) == list(range(first, first + len(claims)))
            and log.count(": error:") == log.count("\nis false\n") == len(claims),
            "Expected false propositions only.\n" + log)
    print(f"Rejected {len(claims)} false head publication claims.")


def changed_sources(work):
    # Prove concrete witnesses against the selected Go projection. For each
    # changed projection reject both the original theorem and its witness.
    first = "[⟨.header, fixed 32 b.head.hash⟩] ++"
    second = "[⟨.snap, fixed 32 b.head.hash⟩] ++"
    changes = (
        ("key", "[76, 97, 115, 116, 70, 97, 115, 116]", "[76, 97, 115, 116, 66, 108, 111, 99, 107]",
         "HeadBytes", "wireUnique", "wire .snap ≠ wire .block"),
        ("puts", f"{first}\n  {second}", f"{second}\n  {first}",
         "HeadMarkers", "entryOrder", "((entries probe).map Entry.key).head? = some .header"),
        ("reader", "hashOf (s .snap)", "hashOf (s .block)",
         "HeadMarkers", "readSources", "readSnapHash db = 12"),
        ("ancient", "data.length = 0 then s", "data.length ≠ 0 then s",
         "HeadMarkers", "canonicalFallback", "canonical db disk 4 = 15"),
        ("width", "data.length < 32", "data.length ≤ 32",
         "HeadRead", "legacyHash", "txHeight db data legacy 7 = some 7"),
        ("caches", ".snap h, .snapGauge h.number, .block h", ".block h, .snapGauge h.number, .snap h",
         "HeadSchedule", "cachePrefixes", "(applyActions initial ((update probe.head .synced).take 5)).snap = probe.head"),
    )
    tests = [f"example : {case[-1]} := by decide\n" for case in changes]
    (work / "Witness.lean").write_text("import HeadLayout\n" + EXAMPLES + "".join(tests))
    invoke(work, "Witness.lean")
    original = (work / "HeadLayout.lean").read_text()
    for (label, before, after, target, theorem, _), test in zip(changes, tests):
        changed = work / label
        require(original.count(before) == 1 and
                (changed / "HeadLayout.lean").read_text() == original.replace(before, after),
                f"Wrong {label} control projection")
        shutil.copyfile(work / "HeadSpec.olean", changed / "HeadSpec.olean")
        for name in ("HeadLayout", "HeadBytes", "HeadMarkers"):
            if name == target:
                break
            compile_module(changed, name, quiet=True)
        src = f"{target}.lean"
        body = (HERE / src).read_text()
        start = body.index(f"theorem {theorem} ")
        end = body.index("\n\n", start)
        lo, hi = body[:start].count("\n") + 1, body[:end].count("\n") + 1
        code = body + "\n" + EXAMPLES
        (changed / src).write_text(code + test)
        log = invoke(changed, src, expected=1)
        errors = re.findall(rf"^{target}\.lean:(\d+):\d+: error: ", log, re.M)
        witness = f"{src}:{code.count(chr(10))+1}:"
        require(any(lo <= int(line) <= hi for line in errors)
                and re.search(rf"^{re.escape(witness)}\d+: error: Tactic .decide. proved", log, re.M)
                and "\nis false\n" in log, f"Expected rejection of {label} in {theorem} and its witness.\n{log}")
        print(f"Changed {label} projection failed {theorem} and its witness.")


def main(work):
    dependencies(work)
    for file in ("HeadLayout.lean", "HeadRows.lean"):
        path = work / file
        require(path.is_file() and path.read_bytes() == (HERE / file).read_bytes(),
                f"Run the head publication projector and review {file}")
    seen = set()
    for name in MODULES:
        seen.update(compile_module(work, name))
    require(seen == REQUIRED, f"Changed head publication results {sorted(seen ^ REQUIRED)}")
    false_claims(work)
    changed_sources(work)
    print(f"Checked {len(seen)} head publication results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
