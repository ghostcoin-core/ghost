"""Check every Era1 reader proof and mutation with the Lean kernel."""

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
run = bridge["run"]
MODULES = (
    "CodecLayout CodecInterval CodecAccess CodecReset CodecSections CodecCursor CodecHistory "
    "CodecValues CodecRange "
    "CodecWork CodecRows CodecCases"
).split()
REQUIRED = {"Ghost.EraCodec." + name for name in (
    "exactMetadata exactMembership exactStop indexBounds exactRelative closesOwned ordinaryAgreement "
    "lastDifference stopAtEnd metadataSuccess openFailed openSuccess outsideRejected offsetSuccess "
    "metadataIO offsetIO ordinaryLookup lastLookup compiledIntervals compiledCloses "
    "ordinaryArrival readyAt terminalMax rowsFrom exactRows exactHeights archiveHeights ordinaryRun "
    "newState resetState retained discard opened sameDecode rawFresh typedPrivate eachStream "
    "rawIndependent typedBuffers complete stopped sameSections exactRecord haltAtError allParts "
    "sameArrival endClear indexClear fieldClear position nextReady errorValue sameStep sameCall "
    "sameTrace initial stepPosition available retry retryIndex cold warm freshRaw reused "
    "headerFailure bodyFailure receiptsFailure rowValue totalFailure exactlyOneStop sameRows "
    "samePairedRows typedCount rawCount sameStartup payloadBuffers batch exercised compiledReads "
).split()}


def reject(work, filename):
    result = subprocess.run([*bridge["LEAN"], filename], cwd=work,
                            env={**os.environ, "LEAN_PATH": str(work)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    require(result.returncode == 1, f"Expected a kernel rejection for {filename}\n{result.stdout}")
    return result.stdout


def false_at(log, name, line):
    loc = rf"^{re.escape(name)}:{line}:\d+: error: Tactic .decide. proved"
    return re.search(loc, log, re.M) and "\nis false\n" in log


def reject_changes(work):
    reset = "⟨src, none, 0, 0, false, old.scratch⟩"

    def reset_change(label, replacement, statement):
        return label, reset, replacement, "CodecReset", "resetState", statement

    changes = (
        ("typed", "privateReuse : Bool := true", "privateReuse : Bool := false",
         "CodecReset", "typedPrivate", "privateReuse = true"),
        ("raw", "publicReuse : Bool := false", "publicReuse : Bool := true",
         "CodecReset", "rawFresh", "publicReuse = false"),
        reset_change("source", "⟨old.source, none, 0, 0, false, old.scratch⟩", "(reset (fresh 1) 2).source = 2"),
        reset_change("failure", "⟨src, some .eof, 0, 0, false, old.scratch⟩", "(reset (fresh 1) 2).error = none"),
        reset_change("lo", "⟨src, none, 1, 0, false, old.scratch⟩", "(reset (fresh 1) 2).lo = 0"),
        reset_change("hi", "⟨src, none, 0, 1, false, old.scratch⟩", "(reset (fresh 1) 2).hi = 0"),
        reset_change("header", "⟨src, none, 0, 0, true, old.scratch⟩", "(reset (fresh 1) 2).header = false"),
        ("decoded", "65536", "32768", "CodecWork", "payloadBuffers", "decodedBytes = 65536"),
        ("size", "sectionHeader : Nat := 8", "sectionHeader : Nat := 7",
         "CodecSections", "sameSections", "sectionHeader = 8"),
        ("tags", "[3, 4, 5, 6]", "[3, 5, 5, 6]", "CodecSections", "sameSections", "fields = [3,4,5,6]"),
        ("offset", "off + (sectionHeader", "off - (sectionHeader",
         "CodecSections", "sameSections", "successor 10 2 = 20"),
        ("limit", "archiveLimit : Nat := 8192", "archiveLimit : Nat := 8191",
         "CodecInterval", "exactMetadata", "badCount 8192 = false"),
        ("empty", "count = 0", "count = 1",
         "CodecInterval", "exactMetadata", "badCount 1 = false"),
        ("missing", "(count : Int) > (bytes", "(count : Int) ≥ (bytes",
         "CodecInterval", "exactMetadata", "shortIndex 32 1 = false"),
        ("height", "count - 1 > modulus", "count - 1 ≥ modulus",
         "CodecInterval", "exactMetadata", "tooHigh (modulus-1) 1 = false"),
        ("lower", "next ≥ start", "next > start",
         "CodecInterval", "exactMembership", "contains 7 1 7 = true"),
        ("end", "next - start < count", "next - start ≤ count",
         "CodecInterval", "exactMembership", "exhausted 100 2 102 = true"),
        ("before", "delta < -base", "delta ≤ -base",
         "CodecInterval", "exactRelative", "invalidRelative 10 (-10) = false"),
        ("after", "delta > -8", "delta ≥ -8",
         "CodecInterval", "exactRelative", "invalidRelative 10 (-8) = false"),
        ("close", "owned && !ok", "owned && ok",
         "CodecInterval", "closesOwned", "closeOn true false = true"),
        ("index", "moreIndex : Bool := false", "moreIndex : Bool := true",
         "CodecCursor", "indexClear", "moreIndex = false"),
        ("field", "moreField : Bool := true", "moreField : Bool := false",
         "CodecCursor", "fieldClear", "moreField = true"),
        ("increment", "next + 1", "next + 2", "CodecCursor", "position", "advance 100 = 101"),
        ("success", "moreSuccess : Bool := true", "moreSuccess : Bool := false",
         "CodecCursor", "nextReady", "moreSuccess = true"),
        ("number", "next + modulus - 1", "next + modulus - 2",
         "CodecCursor", "position", "number 101 = 100"),
        ("eof", "failure = some", "failure ≠ some",
         "CodecCursor", "errorValue", "reported (some .eof) = none"),
    )
    original = (work / "CodecLayout.lean").read_text()
    witnesses = [f"example : {entry[-1]} := by decide\n" for entry in changes]
    preamble = "open Ghost.EraCodec\n"
    (work / "Witness.lean").write_text("import CodecLayout\n" + preamble + "".join(witnesses))
    run([*bridge["LEAN"], "Witness.lean"], work, LEAN_PATH=str(work))
    for (label, old, new, target, theorem, _), witness in zip(changes, witnesses):
        changed = work / label
        layout = (changed / "CodecLayout.lean").read_text()
        require(original.count(old) == 1 and layout == original.replace(old, new),
                f"Unexpected {label} projection")
        # Re-elaborate the dependency chain with a fresh copy of the changed
        # definitions. No compiled unmodified dependency may be reused.
        code = layout
        for module in MODULES[1:]:
            text = (HERE / f"{module}.lean").read_text()
            body = "".join(line for line in text.splitlines(keepends=True)
                           if not line.startswith(("import ", "#print axioms")))
            if module == target:
                start = body.index(f"theorem {theorem} ")
                end = body.index("\n\n", start)
                lo = (code + body[:start]).count("\n") + 1
                hi = (code + body[:end]).count("\n") + 1
                code += body[:end] + "\nend Ghost.EraCodec\n" + preamble
                break
            code += body
        name = "Changed.lean"
        (changed / name).write_text(code + witness)
        log = reject(changed, name)
        lines = re.findall(r"^Changed\.lean:(\d+):\d+: error: ", log, re.M)
        require(any(lo <= int(line) <= hi for line in lines)
                and false_at(log, name, code.count("\n") + 1),
                f"Expected {label} to fail in {theorem} and its witness\n{log}")
        print(f"Changed {label} projection failed {theorem} and its witness.")


def reject_statements(work):
    prefix = """import CodecCases
import CodecRange
open Ghost.EraCodec
def failed : Failures := ⟨.other 1,.other 2,.other 3,.other 4,.other 5⟩
def lastMeta : Metadata := ⟨64,modulus-1,1⟩
def lastWords : Archive := ⟨.ok 64,fun p => .ok (if p = 56 then 1 else modulus-1),fun _ => .ok (-8)⟩
def stopRow : Output := ⟨false,101,100,none,none⟩
def testData : Streams Nat := ⟨3,4,5,6⟩
def liveRow : Output := original 100 (.ready testData)
def indexOf (n : Nat) (_ : Streams Start) := some n
"""
    wrong = (
        "(readMetadata lastWords failed).toOption = none",
        "(readOffset lastWords failed lastMeta (modulus-1)).toOption = none",
        "(wrappedLookup lastWords failed lastMeta (modulus-1)).toOption = some 24",
        "(openResult lastWords failed true).2 = true",
        "edges.length = 4",
        "owners.length = 3",
        "admitted 8192 (modulus-1) 2 = true",
        "admitted 31 0 1 = true",
        "admitted 32 0 0 = true",
        "admitted 90000 0 8193 = true",
        "invalidRelative 9 (-10) = false",
        "invalidRelative 9 (-7) = false",
        "closeOn false false = true",
        "closeOn true true = true",
        "wrappedEnd (modulus-1) 1 (modulus-1) = false",
        "exhausted (modulus-1) 1 (modulus-1) = true",
        "exhausted (modulus-1) 1 0 = false",
        "number (advance (modulus-1)) = 0",
        "reported (some (.other 7)) = none",
        "(step true none 8 (.indexError .eof)).more = true",
        "(step true none 8 (.fieldError .eof)).more = false",
        "(step true none 8 (.fieldError .eof)).next = 9",
        "(step false none 8 .ending).value.isSome = true",
        "created true none = 0",
        "created false (some ⟨fresh 1,fresh 2,fresh 3,4⟩) = 0",
        "created true (some ⟨fresh 1,fresh 2,fresh 3,4⟩) = 3",
        "scratchBytes true [⟨1,2,3,4⟩,⟨5,6,7,8⟩] = 852180",
        "(visible (reset ⟨1,some .eof,0,1,true,[7]⟩ 2)).pending = [7]",
        "(scan (fun _ _ => .failed .eof) 0 fields).trace.length = 4",
        "trials.length = 11",
        "collect indexOf [] = some []",
        "collect indexOf [stopRow,stopRow] = some []",
        "collect indexOf [liveRow] = some [100]",
        "collect indexOf [liveRow,stopRow] = some [101]",
        "collect indexOf [original 100 (.fieldError .eof),stopRow] = some []",
    )
    name = "FalseClaims.lean"
    (work / name).write_text(prefix + "".join(f"example : {claim} := by decide\n" for claim in wrong))
    log = reject(work, name)
    require(log.count("\nis false\n") == len(wrong) and
            all(false_at(log, name, prefix.count("\n") + i + 1) for i in range(len(wrong))),
            f"Expected all false claims to fail by reduction\n{log}")
    print(f"Rejected {len(wrong)} false Era1 reader claims.")


def check(work):
    found = set()
    for name in MODULES:
        lean = name + ".lean"
        if name in ("CodecLayout", "CodecRows"):
            require((work / lean).read_bytes() == (HERE / lean).read_bytes(),
                    f"Projection changed for {name}")
        else:
            shutil.copyfile(HERE / lean, work / lean)
        output = run([*bridge["LEAN"], "-o", name + ".olean", lean], work, LEAN_PATH=str(work))
        found.update(bridge["check_axioms"](output, name))
    require(found == REQUIRED, f"Review the checked Era1 reader statements {found ^ REQUIRED}")
    reject_changes(work)
    reject_statements(work)
    print(f"Checked {len(found)} Era1 reader theorems.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
