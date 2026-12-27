"""Exercise the selected source and installer checks with temporary records only."""

from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PUBLISHERS = {
    ".github/hosting/check-site.mjs": "fe70dfdeac495f6c67b4da8fb052525d4eb91fd54a670372c0f857ebb0cce083",
    ".github/hosting/check-live.mjs": "4becc27586ecb97998fbe46fbaf4440957735b6bf215b84e97125ac640927d72",
    ".github/workflows/deploy-wallet.yml": "37d2c975d6f9c62e4686fc7a57b0cfc7b9392f399bcbbd25328d8b037c11c9b9",
    ".github/workflows/deploy-webapp.yml": "2f4397aa27916c61fa073e31f2f08a2401babaeb9042d5b4d0f2e2df9b9177e6",
}
PINS = {
    "docs/source.md": "1c04a5a8c98489fadde6fe24330a307b02e6c971a9149a9ea38a088567983b89",
    ".github/workflows/publish.yml": "82066790b05a384b2e365286378d4222de6297e4c8b933ecb87def9068a1b747",
    "install/publish-checked.sh": "b2b87a71b7f2087a05c34f26742220d40c4bbbc89ca5d2600fcdba6d4b653e9e",
    "install/publish_test.go": "41077a1c3af97a83add07404bc0d5535dd298364dceff7682418e271759d4587",
    "install/testdata/publish.sh": "e0e16c819be74bc15c136e587fe8db40a9c20f6f20d9c3397fadcc9b8b606bb2",
    ".github/workflows/release.yml": "ad35920dafe5dc2550ce38cd461d8bfc2646c5335e067686b3c55f9e7cba3410",
    ".github/workflows/ci.yml": "a002f923560ff6074b0d83589d164d19c9a690fc622b32a5eb492275a198b50d",
    "build/check-reproducible.sh": "0d77c171472a604f8a220d6fccdf937b967825c361e3f09432c1d44248b2c595",
    "build/dashboard.sh": "8bcd0b0a7f2ea56890343e806489a73474f6bae0448713b01a9640ef4e373ba8",
    "build/native-release.sh": "d50d2ee1b7c42fbd1c648a2de920ad256f455bc1a65563eb9d38452aba2a7674",
    "build/asmtrim/main.go": "95e9e21eb31b128fb457c8132d0ac9041007d8abff744b01505f56fdad159da0",
    "build/asmtrim/main_test.go": "62b4d9ec5937dbdea82d5d2651a0b946ba53c638644f1b8630082b5e80823bb0",
    "build/release-go.sh": "d80b8955afb13e4dcc3cc1131b8df4d978fc39fd7c0cae0831959a2850402886",
    "build/dashboard-commit": "03ffe4b9bf7441e827b965fed392f5c81652ac93f7daaf9caf05c90525f26b75",
    "build/dashboard_test.sh": "9c48e5351d35cdf93c9e0a1f96a585b08a0a665dc0119671acda91a95e84c590",
    "build/linux-release.dockerfile": "025707471fa896d8f64875e992483f251d0b6e0d3ac695b5030c725edb52a4c8",
    "build/linux-release.sh": "51eb5a7af58123d00712daf4ac60984427606c17d413be1570070caf08800239",
    "build/ci.go": "f2c3b9ea12726ebef434e83a3d98e2f73404648f918c70adb0d76bcc6de81261",
    "build/ci-gate.sh": "5dd736a41f6125c6057aac1899e1dd1eede9b8296637f6e00c10752abb32a149",
    "go.mod": "ecd356a8aab3ef33326a0e010c43ced92b594b6e92c820f7a11ef480f1ea3ca1",
    "go.sum": "b70cea1473f16a0aff690a2740d5428be08d1f6d02f0eea30e47c0bad14db490",
    "rust-toolchain.toml": "20730b26d9f030a90c5e7485983ec9b4ac40b10673f73a9123caf2d7fd3eaf86",
    "ghostverifier/Cargo.toml": "6f8ca3aeb8ca86b03f3a55a2caaee8ca1df7cb7a9d72040e5933aefe1dc5cb73",
    "ghostverifier/Cargo.lock": "fff6b283ec040474a93581e5c52e09d4186ae4c20842dc1dd0e96ea6dafac6f7",
    "install/internal/releasearchive/archive.go": "69a178661bf1bab65e74aa9f931f317c9ffa25a391ea077281e7357bacba5bb0",
    "install/internal/releasearchive/archive_test.go": "7f92b28a2f40fd032d1ee155f607d76e94d6d69ba6307c76bf95cfae04e6c0e0",
    "install/pack/main.go": "9753e2a03ca57df85c886da06021298db324d2e1302c9835654ef4f442411e3f",
    "install/recovery/authority/approval_test.go": "9bea9d19692a2818f111ba3e43266a9a94588fbfb056cb63c9bdb4523a551ad9",
    "install/recovery/authority/candidate.go": "a47b6a378d1bf0305e3ac404d32f4380794e15cdfc577b1361839aa55f994d4a",
    "install/recovery/authority/keys.go": "c41a2478b6299b4aad4c7d69831e56819af2fe0fc5495b50299aac0d46970ab3",
    "install/recovery/authority/main.go": "ff0b29609cc4bd5db21bf2dd74902c2a745309cf61d12b68c27db7cdc7bb6c72",
    "install/recovery/go.mod": "617dc6f5ae40cf1acf8e1baacd64e6bfc3cbe1b0a0dce1a0ab9843c9a691d276",
    "install/recovery/go.sum": "8ad79e3e175c994911116b9ab2ce0902b4d0e67c4ccb51be5db4302e1eb09ae9",
    "install/recovery/internal/local/local.go": "e19f95c271dd2f94dd5739d4998017b51e7a447d0db9f01b3f15c9a26bea9aeb",
    "install/internal/handoff/handoff.go": "be1111d352cb7fb61ab16c1ebf67235fae2bcdfb2e3cd3588686cec9719f7535",
    "install/review-policy.sh": "e00c5da865631f5ef7cb986f3d2cd8874c631345504745b1fe4b1ba89417c580",
    "install/review-release.sh": "a1cb95ada5acc20191c226e0fec8d550667eda20bab1566c50b7b5c5e16d90de",
    "install/recovery/sign/main.go": "493f816e59121ca3c67d6358940c5143336795b526b5575e3750d488f5dc1488",
    "install/recovery/sign/main_test.go": "aa1801fdc3a7bf527ac23fc344c120a0aee45fff0ca2744ca35953052ecbb6df",
    "install/testdata/review.sh": "d08b39a138ab109bc382160536fd497a095dc1f589a38c6b0b94afe49d14939a",
    "install/testdata/test-review.sh": "3db721672f58fb7478e733187498a9acf6489f3e9f31f445cf0778a2d9754cec",
    "install/approval_test.go": "18adca72d5e07a488c7d19ffc1287619c8703f5ece58d22274ae24d2f164f592",
    "install/check-approval.sh": "658bbb57e145ee54117b5510b57dee7b648271e66cec7f77ca217cec377b50d1",
    "install/check-publication.sh": "42c854eefac95ad15241bf0409c3885c2f1e1d131859c50ab72163436859dff8",
    "install/checkcandidate/main.go": "64d5a3eb9640edbd9c5cbcf32880281e0f31f4f6dbbb05994bd338ddc22f60aa",
    "install/install.sh": "d255f319d9092118cb8af7fa7dccdd14d096f259d7ef9c8c2ffbe91bbb9722fb",
    "install/install_test.go": "073ffc16e146290ce932528f4ebad75af96bbeab5b75739808e1726ee392429e",
    "install/internal/approval/approval.go": "502c53acba88830304d5d4c33dcb232da62eefe1c372ae9903d8aa417f528ee8",
    "install/pin-verifier-hashes.sh": "e0df7563ea6587f673ff2e47c5537a69b6e322262bb01d2c539acef3961be069",
    "install/pin_test.go": "ad83a05ed375f8c811eea63ee8bc2333faf8dbbe523aed46d86a2c2943ca9e37",
    "install/verify/approval.go": "a7b938dba8e7c0cc3148da3993835f7188f5bba745cfcb61cf9a36e9dd174e73",
    "install/verify/approval_test.go": "aaab679ab04741ca81254db4b016b4d62be088467721f8ca2f3b60916f6d02d2",
    "install/verify/lock_other.go": "7cb4e51722fe74f6a1d5dcfb846186401e5f82cdc715a0f8000157b02683cfdf",
    "install/verify/lock_unix.go": "f8b4ce05574387901401365792b04666a04170ab83b43761632adca8ee6871e5",
    "install/verify/main.go": "5791a70c10750547cddf8777659374e2f1f6c0d63420552d998cfc01da589b1c",
}
CASES = [(0, 0, 0), (5, 0, 5), (7, 7, 7), (5, 7, 5), (8, 7, 7), (5, 6, 8)]


def functions(source):
    shell = "set -eu\nrefuse() { exit 79; }\n"
    for name in ("sha256", "approval_state", "require_authority", "installed_build",
                 "check_not_older", "check_installed_release"):
        token = "\n" + name + "() {\n"
        if source.count(token) != 1:
            raise SystemExit(f"Review {name}")
        start = source.index(token)
        end = source.index("\n}\n", start)
        shell += source[start:end + 3]
    return shell + """
base=$1
work=$2
release_build=$3
mode=$4
update_root=$5
require_authority
check_not_older "$6"
check_installed_release "$6"
"""


def observe(work, script, index, state):
    mirror, pinned, running = state
    records = work / f"state{index}"
    records.mkdir()
    if mirror:
        (records / "release-build").write_text(str(mirror) + "\n")
    if pinned:
        h = sha256(b"installer1").hexdigest()
        (records / "update-approval").write_text(f"{pinned} {h} authority1\n")
    out = []
    for mode, root, digest, build in product(("manual", "update"), (1, 2), (1, 2), range(5, 10)):
        target = work / f"bytes{digest}"
        result = subprocess.run(
            ["sh", "-c", script, "sample", records, target, str(running), mode,
             f"authority{root}", str(build)], cwd=work, env={"PATH": os.environ["PATH"], "HOME": str(work)},
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False
        )
        if result.returncode not in (0, 79) or result.stderr or result.stdout:
            raise SystemExit(f"Installer check did not finish normally for sample {index}")
        out.append("true" if result.returncode == 0 else "false")
    return out


def schedule_decisions(source, work):
    """Run the actual flag and legacy handoff branches in an empty environment."""
    def block(start):
        if source.count(start) != 1:
            raise SystemExit("Review the installer schedule extraction")
        pos = source.index(start)
        end = "\n\tfi\n"
        return source[pos:source.index(end, pos) + len(end)]

    flags = block("\n\tauto_update=0\n")
    legacy = block('\n\tif [ "$mode" = update ] && [ "${GHOST_NEWEST_INSTALLER:-}" = 1 ]; then\n')
    rows = ["import Choice", "import UpdateCases", "open Ghost.Updates"]
    values = (None, "", "0", "1", "01", "true", "1 ")
    for request, veto in product(values, repeat=2):
        env = {}
        if request is not None:
            env["GHOST_AUTO_UPDATE"] = request
        if veto is not None:
            env["GHOST_NO_UPDATE"] = veto
        result = subprocess.run(
            ["sh", "-eu", "-c", flags + 'echo "$auto_update"'], cwd=work, env=env,
            capture_output=True, check=True, text=True)
        if result.stdout not in ("0\n", "1\n") or result.stderr:
            raise SystemExit("Unexpected output from the schedule check")
        observed = "true" if result.stdout == "1\n" else "false"
        args = f'{json.dumps(request or "")} {json.dumps(veto or "")}'
        rows.append(f"example : optIn {args} = {observed} := by decide")

    for parent, source_kind in (("1", "oldUpdater"), ("2", "manual")):
        result = subprocess.run(
            ["sh", "-eu", "-c", "refuse() { exit 79; }\n" + legacy],
            cwd=work, env={"mode": "update", "GHOST_NEWEST_INSTALLER": parent}, capture_output=True)
        if result.returncode not in (0, 79) or result.stderr or result.stdout:
            raise SystemExit("Unexpected result from the handoff check")
        refused = "true" if result.returncode == 79 else "false"
        rows.append(f"example : (requests true [(.{source_kind},finishRetry)]).isEmpty = {refused} := by decide")
    (work / "ChoiceRows.lean").write_text("\n".join(rows) + "\n")
    print(f"Recorded {len(rows) - 3} schedule and handoff decisions.")


def source_decisions(node, work):
    """Run the pinned guide's jq selection on synthetic verification output."""
    guide = (node / "docs/source.md").read_text()
    select = guide.split("jq -e --arg digest \"$digest\" '\n")[1].split("' verified.json > hashes.json")[0]
    names = ("geth-darwin-amd64", "geth-darwin-arm64", "geth-linux-amd64",
             "geth-linux-arm64", "ghost-node.tar")

    def subjects(values):
        entries = [{"name": name, "digest": {"sha256": f"{value:064x}"}}
                   for name, value in zip(names, values[:5])]
        if values[5]:
            entries[0]["extra"] = values[5]
        return entries

    def table(values):
        return "⟨" + ",".join(map(str, values)) + "⟩"

    def statement(push, entries):
        event = "push" if push else "pull_request"
        build = {"internalParameters": {"github": {"event_name": event}}}
        return {"verificationResult": {"statement": {
            "subject": entries, "predicate": {"buildDefinition": build}}}}

    original = (11, 12, 13, 14, 15, 0)
    a = (True, original)
    pr = (False, original)
    older = (True, (11, 12, 13, 14, 16, 0))
    cases = [[], [a], [pr], [older], [a, a], [pr, a], [a, older], [older, pr, a]]
    for index in range(4):
        alternative = list(original)
        alternative[index] += 30
        cases.extend(([a, (True, alternative)], [(True, alternative), a], [(True, alternative)]))
    annotated = (True, (11, 12, 13, 14, 15, 1))
    cases.extend(([a, annotated], [annotated, annotated]))
    rows = ["import SourceRecord", "open Ghost.Updates", ""]
    for i, case in enumerate(cases):
        offered = []
        typed = []
        for j, (push, values) in enumerate(case):
            entries = subjects(values)
            if (i + j) % 2:
                entries.reverse()
            offered.append(statement(push, entries))
            typed.append(f"({str(push).lower()}, {table(values)})")
        result = subprocess.run(["jq", "-e", "--arg", "digest", f"{15:064x}", select],
                                input=json.dumps(offered), text=True, capture_output=True)
        if result.returncode == 0:
            accepted = json.loads(result.stdout)
            values = [int(e["digest"]["sha256"], 16) for e in accepted]
            values.append(accepted[0].get("extra", 0))
            if len(accepted) != len(names) or accepted != subjects(values):
                raise SystemExit("Unexpected subject selection")
            answer = "some " + table(values)
        elif result.returncode == 5 and "missing or conflicting record" in result.stderr:
            answer = "none"
        else:
            raise SystemExit(f"Unexpected jq result in source observation {i}")
        rows.append(f"example : selectSource 15 [{', '.join(typed)}] = {answer} := by decide")

    valid = subjects(original)
    malformed = [valid[:-1], valid + [valid[0]], [valid[1]] + valid[1:],
                 [dict(valid[0], digest={"sha256": "g" * 64})] + valid[1:]]
    for items in malformed:
        result = subprocess.run(["jq", "-e", "--arg", "digest", f"{15:064x}", select],
                                input=json.dumps([statement(True, items)]), text=True, capture_output=True)
        if result.returncode != 5 or "missing or conflicting record" not in result.stderr:
            raise SystemExit("Expected refusal of a malformed subject list")
    target_filter = guide.split("expected=$(jq -er --arg name ")[1].split("'")[1]
    for name, platform in zip(names, ("darwinAMD", "darwinARM", "linuxAMD", "linuxARM")):
        digest = subprocess.check_output(
            ["jq", "-er", "--arg", "name", name, target_filter],
            input=json.dumps(valid), text=True).strip()
        rows.append(f"example : matchesBuild 15 [(true,{table(original)})] .{platform} "
                    f"{int(digest, 16)} = true := by decide")
    (work / "SourceExamples.lean").write_text("\n".join(rows) + "\n")
    print(f"Recorded {len(cases)} source decisions, four targets and rejected {len(malformed)} malformed records.")


def rebuild_decisions(node, work):
    """Compare the pinned CI block with Lean on named digest files."""
    selector = ["bash", str(node / "build/release-go.sh")]
    pin = subprocess.check_output([*selector, "version"], cwd=node, text=True)
    if pin != "version=1.26.9\n":
        raise SystemExit("Review the release compiler against the pinned workflows")
    subprocess.run([*selector, "check"], cwd=node, check=True)
    source = (node / ".github/workflows/ci.yml").read_text()
    marker = "      - name: Two machines built the same linux-amd64 node and dashboard\n        run: |\n"
    if source.count(marker) != 1:
        raise SystemExit("Review the Linux rebuild comparison")
    script = source.split(marker)[1]
    if not all(line.startswith("          ") for line in script.splitlines()):
        raise SystemExit("Unexpected workflow step after the comparison")
    names = ("geth-linux-amd64", "ghost-dash-linux-amd64")
    files = [name + suffix + ".sha256" for suffix in ("", "-build") for name in names]
    rows = []
    for i, case in enumerate(product((None, 1, 2), repeat=4)):
        directory = work / f"rebuild-{i}"
        directory.mkdir()
        for j, name in enumerate(files):
            value = case[j]
            if value is not None:
                (directory / name).write_bytes(f"{value:064x}\n".encode("ascii"))
        result = subprocess.run(
            ["bash", "-e", "-o", "pipefail", "-c", script], cwd=directory,
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
        )
        if result.returncode not in (0, 1, 2):
            raise SystemExit(f"Could not run the comparison for {case}")
        rows.append("true" if result.returncode == 0 else "false")
    expected = (HERE / "RebuildCases.lean").read_text()
    if expected.count("\ndef observed : List Bool := [\n") != 1:
        raise SystemExit("Missing Lean comparison record")
    body = expected.split("\ndef observed : List Bool := [\n")[1].split("]\n", 1)[0]
    if rows != [word.strip() for word in body.split(",")]:
        raise SystemExit("Linux two-program digest decisions changed")
    print("Compared 81 pairs of build results against the recorded CI decisions.")


def check_results(result, tests):
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in tests:
        if result.stdout.count(f"--- PASS: {name} (") != 1:
            raise SystemExit(f"Expected one successful {name}")


def project(node, work):
    root = HERE.parents[2]
    for name, digest in PUBLISHERS.items():
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the publication model against {name}")
    subprocess.run([
        "node", "--test", "webapp/test/hosted-candidate.test.mjs", "webapp/test/hosting.test.mjs",
    ], check=True, cwd=root)
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the updated installer mapping for {name}")
    work.mkdir()
    source_decisions(node, work)
    rebuild_decisions(node, work)
    source = (node / "install/install.sh").read_text()
    if (node / "install/review-policy.sh").read_text().splitlines().count("review_app=offline") != 1:
        raise SystemExit("Review the offline publication policy")
    schedule_decisions(source, work)
    script = functions(source)
    verifier = (node / "install/internal/approval/approval.go").read_text()
    if verifier.splitlines().count("const Lifetime = 30 * 24 * time.Hour") != 1:
        raise SystemExit("Review approval lifetime")
    for value in (1, 2):
        target = work / f"bytes{value}"
        target.mkdir()
        (target / "install.sh").write_bytes(f"installer{value}".encode())
    lines = ["namespace Ghost.Updates.Samples\n"]
    for i, case in enumerate(CASES):
        out = observe(work, script, i, case)
        lines.append(f"def state{i} : List Bool := [")
        rows = [", ".join(out[j:j+10]) for j in range(0, len(out), 10)]
        lines.append("  " + ",\n  ".join(rows) + "]\n")
    lines.append("end Ghost.Updates.Samples\n")
    rows = work / "RecordRows.lean"
    rows.write_text("\n".join(lines))
    expected = HERE / rows.name
    if rows.read_bytes() != expected.read_bytes():
        raise SystemExit("Numbered installer decisions changed")
    # Use an overlay so the package's own checks and the Lean projection
    # exercise the same unmodified Go sources.
    authority = node / "install/recovery/authority"
    target = authority / "offline_observations_test.go"
    if target.exists():
        raise SystemExit("Unexpected release observations in the node")
    overlay = work / "offline.json"
    output = work / "offline-rows.txt"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "offline_test.go")}}))
    tests = ("TestReleaseObservations", "TestGuardrails", "TestIndependentApproval")
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", str(overlay),
        "-run", "^(" + "|".join(tests) + ")$", ".",
    ], cwd=authority, env=dict(os.environ, OFFLINE_OBSERVATIONS=str(output)),
        stdout=subprocess.PIPE, text=True, check=False)
    check_results(result, tests)
    signer_tests = ("TestFileHandoff", "TestNoHostedSigner")
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v",
        "-run", "^(" + "|".join(signer_tests) + ")$", "./sign",
    ], cwd=authority.parent, stdout=subprocess.PIPE, text=True, check=False)
    check_results(result, signer_tests)
    if len(output.read_text().splitlines()) != 17:
        raise SystemExit("Incomplete offline approval observations")
    for package, tests in (
        ("./install/internal/releasearchive", ("TestArchiveContents", "TestRejectInvalidStage")),
        ("./install/verify", ("TestOfflineApproval",)),
        ("./install", ("TestOfflineUpdateHandoff", "TestOfflinePublication", "TestPublicationReceipts",
                       "TestPublishedInventory")),
    ):
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-v", "-run",
            "^(" + "|".join(tests) + ")$", package,
        ], cwd=node, stdout=subprocess.PIPE, text=True, check=False)
        check_results(result, tests)
    print("Checked 240 installer decisions, approval verification and the publication gates.")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
