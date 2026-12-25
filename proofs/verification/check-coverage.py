#!/usr/bin/env python3
"""Verify the Lean proof coverage matrix against the codebase and threat model."""

import argparse
import glob
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
VERIF = ROOT / "proofs" / "verification"
COVERAGE_PATH = VERIF / "coverage.json"
DOC_PATH = ROOT / "docs" / "verification-coverage.md"
THREAT_MODEL = ROOT / "docs" / "threat-model.md"
NODE_COMMIT_PATH = ROOT / "webapp" / "test" / "e2e" / "NODE_COMMIT"

CI_WORKFLOW = ROOT / ".github" / "workflows" / "ci.yml"
VALID_LEVELS = {"L1", "L2", "L3", "L4", "TCB", "Disclaimer"}
REQUIRED_ENTRYPOINTS = [
    "tx-0x50-v1",
    "tx-0x50-v2",
    "tx-0x51",
    "tx-0x52",
    "tx-0x53",
    "tx-0x54",
    "tx-0x55",
    "tx-0x56",
    "tx-0x57",
    "tx-0x58-refused",
    "tx-legacy-refused",
    "precompile-0x51",
    "precompile-0x60",
    "precompile-0x61",
    "precompile-0x62",
]


def fail(msg: str) -> None:
    raise SystemExit(f"coverage check failed: {msg}")


def strip_lean_comments(text: str) -> list[tuple[int, str]]:
    """Return (line_no, code_without_comments) lines for Lean 4 files."""
    out = []
    block_depth = 0
    for lineno, raw in enumerate(text.splitlines(), 1):
        if not block_depth and '"' not in raw and "--" not in raw and "/-" not in raw:
            out.append((lineno, raw))
            continue
        i = 0
        n = len(raw)
        buf = []
        in_str = False
        while i < n:
            if block_depth > 0:
                if i + 1 < n and raw[i : i + 2] == "/-":
                    block_depth += 1
                    i += 2
                elif i + 1 < n and raw[i : i + 2] == "-/":
                    block_depth -= 1
                    i += 2
                else:
                    i += 1
                continue
            if in_str:
                if raw[i] == "\\" and i + 1 < n:
                    i += 2
                elif raw[i] == '"':
                    in_str = False
                    i += 1
                else:
                    i += 1
                continue
            if raw[i] == '"':
                in_str = True
                buf.append('""')
                i += 1
            elif i + 1 < n and raw[i : i + 2] == "--":
                break
            elif i + 1 < n and raw[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            else:
                buf.append(raw[i])
                i += 1
        out.append((lineno, "".join(buf)))
    return out


def parse_ci_jobs() -> set[str]:
    """Return all top-level job IDs defined in .github/workflows/ci.yml."""
    text = CI_WORKFLOW.read_text(encoding="utf-8")
    jobs = set()
    in_jobs = False
    for line in text.splitlines():
        if re.match(r"^jobs:\s*$", line):
            in_jobs = True
            continue
        if in_jobs and re.match(r"^\S", line):
            break
        if in_jobs:
            m = re.match(r"^  ([a-zA-Z0-9_-]+):\s*$", line)
            if m:
                jobs.add(m.group(1))
    return jobs


def scan_lean_packages():
    """Recursively scan all Lean files under proofs/verification for hygiene and #print axioms."""
    pkg_files: dict[str, list[Path]] = {"(root)": []}
    for f in sorted(VERIF.rglob("*.lean")):
        rel = f.relative_to(VERIF)
        if any(part in {".lake", "build", "target"} for part in rel.parts):
            continue
        pkg = "(root)" if len(rel.parts) == 1 else rel.parts[0]
        pkg_files.setdefault(pkg, []).append(f)

    stats = {}
    for pkg in sorted(pkg_files.keys(), key=lambda p: (p != "(root)", p)):
        files = pkg_files[pkg]
        total_lines = 0
        theorems = 0
        printed = set()
        for f in files:
            raw = f.read_text(encoding="utf-8")
            lines = strip_lean_comments(raw)
            total_lines += len(lines)
            ns_stack: list[str] = []
            for lineno, code in lines:
                s = code.strip()
                if not s:
                    continue
                # Only run a pattern when its required literal is present.
                if "sorry" in s and re.search(r"\bsorry\b", s):
                    fail(f"forbidden 'sorry' in {f.relative_to(ROOT)}:{lineno}")
                if "native_decide" in s and re.search(r"\bnative_decide\b", s):
                    fail(f"forbidden 'native_decide' in {f.relative_to(ROOT)}:{lineno}")
                if "axiom" in s and re.match(r"^(?:private\s+|protected\s+)?axiom\s+", s):
                    fail(f"forbidden custom axiom in {f.relative_to(ROOT)}:{lineno}")
                if "opaque" in s and re.match(r"^(?:private\s+|protected\s+)?opaque\s+", s):
                    fail(f"forbidden opaque definition in {f.relative_to(ROOT)}:{lineno}")
                # Check tactic 'admit' (standalone tactic line, 'by admit', or '; admit'; not 'simp [admit, ...]' referring to def admit)
                if "admit" in s and (
                    re.match(r"^(?:[·|]\s*)?admit\s*$", s)
                    or re.search(r"\bby\s+admit(?:\s*[;)\]}]|$)", s)
                    or re.search(r";\s*admit(?:\s*[;)\]}]|$)", s)
                ):
                    fail(f"forbidden 'admit' tactic in {f.relative_to(ROOT)}:{lineno}")
                if not s.startswith(("theorem", "lemma", "private", "protected", "namespace", "end", "#print")):
                    continue
                if re.match(r"^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+", s):
                    theorems += 1
                m_ns = re.match(r"^namespace\s+([\w.]+)", s)
                if m_ns:
                    ns_stack.append(m_ns.group(1))
                m_end = re.match(r"^end\s+([\w.]+)", s)
                if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                    ns_stack.pop()
                m_ax = re.match(r"^#print\s+axioms\s+([\w.]+)", s)
                if m_ax:
                    name = m_ax.group(1)
                    if ns_stack and not name.startswith(ns_stack[0] + ".") and name != ns_stack[0]:
                        full = ".".join(ns_stack) + "." + name
                    else:
                        full = name
                    printed.add(full)
                    printed.add(name)
        stats[pkg] = {
            "files": len(files),
            "lines": total_lines,
            "theorems": theorems,
            "printed": printed,
        }
    return stats


def parse_threat_model_claims():
    text = THREAT_MODEL.read_text(encoding="utf-8")
    found = re.findall(r"^\|\s*(C\d+)\s*\|", text, re.M)
    seen = []
    for c in found:
        if c not in seen:
            seen.append(c)
    return seen


def render_markdown(data, stats) -> str:
    total_files = sum(s["files"] for s in stats.values())
    total_lines = sum(s["lines"] for s in stats.values())
    total_theorems = sum(s["theorems"] for s in stats.values())
    total_pkgs = len(stats)

    level_counts = {lvl: 0 for lvl in ("L4", "L3", "L2", "L1", "TCB", "Disclaimer")}
    for c in data["claims"]:
        level_counts[c["level"]] += 1
    proved_claims = sum(level_counts[k] for k in ("L1", "L2", "L3", "L4"))
    total_claims = len(data["claims"])

    ep_proved = sum(1 for e in data["entrypoints"] if e["level"] in {"L1", "L2", "L3", "L4"})
    ep_total = len(data["entrypoints"])

    lines = [
        "# Verification coverage",
        "",
        "Generated from [coverage.json](../proofs/verification/coverage.json) by",
        "`python3 -B proofs/verification/check-coverage.py --write`. Do not edit by hand.",
        "Reproduce every Lean verification suite, coverage check, and root-key digest",
        "check in one command with `scripts/verify-release.sh`.",
        "",
        "## Summary",
        "",
        "| Metric | Value |",
        "| --- | --- |",
        f"| Pinned node commit | `{data['node_commit']}` |",
        f"| Lean verification packages | {total_pkgs} |",
        f"| Lean source files | {total_files} |",
        f"| Lean lines | {total_lines} |",
        f"| Checked theorems and lemmas | {total_theorems} |",
        f"| Forbidden constructs (`sorry`, `admit`, custom `axiom`, `native_decide`) | 0 |",
        f"| Threat-model claims with Lean proofs (`L1`–`L4`) | {proved_claims} / {total_claims} |",
        f"| Chain entry points and precompiles with Lean proofs (`L1`–`L4`) | {ep_proved} / {ep_total} |",
        "",
        "## Proof strength levels",
        "",
        "| Level | Meaning |",
        "| --- | --- |",
        "| `L1` | Source-pinned Lean 4 protocol model with AST/symbolic checks, test overlays, and negative controls. |",
        "| `L2` | Complete exported symbolic AIR circuit constraints checked in Lean 4 over full-height traces. |",
        "| `L3` | Mechanically AST/code-extracted production Rust or Go functions verified directly in Lean 4. |",
        "| `L4` | Mechanized cryptographic game-hopping reduction in Lean 4 with explicit primitive assumptions. |",
        "| `TCB` | Outside formal proof (cryptographic hardness, proof-of-work economics, operational/hardware limits). |",
        "| `Disclaimer` | Explicit non-guarantee recorded in the threat model. |",
        "",
        "## Packages",
        "",
        "| Package | Level | CI job | Files | Lines | Theorems | Scope |",
        "| --- | --- | --- | ---: | ---: | ---: | --- |",
    ]

    for pkg_entry in data["packages"]:
        name = pkg_entry["name"]
        st = stats[name]
        link = (
            "[`(root)`](../proofs/verification/README.md)"
            if name == "(root)"
            else f"[`{name}`](../proofs/verification/{name}/README.md)"
            if (VERIF / name / "README.md").is_file()
            else f"`{name}`"
        )
        lines.append(
            f"| {link} | `{pkg_entry['level']}` | `{pkg_entry['ci_job']}` | {st['files']} | {st['lines']} | {st['theorems']} | {pkg_entry['summary']} |"
        )

    lines.extend(
        [
            "",
            "## Entry points and precompiles",
            "",
            "| Entry point | Level | Packages | Verified theorems | Explicit trust boundary |",
            "| --- | --- | --- | --- | --- |",
        ]
    )

    for ep in data["entrypoints"]:
        pkgs_str = ", ".join(f"`{p}`" for p in ep["packages"]) if ep["packages"] else "none"
        thms_str = ", ".join(f"`{t}`" for t in ep["theorems"]) if ep["theorems"] else "none"
        lines.append(
            f"| `{ep['id']}` ({ep['label']}) | `{ep['level']}` | {pkgs_str} | {thms_str} | {ep['assumptions']} |"
        )

    claim_range = f"{data['claims'][0]['id']}–{data['claims'][-1]['id']}" if data["claims"] else "none"
    lines.extend(
        [
            "",
            f"## Threat-model claims ({claim_range})",
            "",
            "| Claim | Level | Packages | Verified theorems | Explicit trust boundary |",
            "| --- | --- | --- | --- | --- |",
        ]
    )

    for c in data["claims"]:
        pkgs_str = ", ".join(f"`{p}`" for p in c["packages"]) if c["packages"] else "none"
        thms_str = ", ".join(f"`{t}`" for t in c["theorems"]) if c["theorems"] else "none"
        lines.append(
            f"| `{c['id']}` ({c['summary']}) | `{c['level']}` | {pkgs_str} | {thms_str} | {c['assumptions']} |"
        )

    lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate docs/verification-coverage.md")
    args = parser.parse_args()

    stats = scan_lean_packages()
    data = json.loads(COVERAGE_PATH.read_text(encoding="utf-8"))

    expected_commit = NODE_COMMIT_PATH.read_text(encoding="utf-8").strip()
    if data.get("node_commit") != expected_commit:
        fail(f"node_commit {data.get('node_commit')!r} != NODE_COMMIT {expected_commit!r}")

    registered_pkgs = {p["name"]: p for p in data.get("packages", [])}
    actual_pkgs = set(stats.keys())
    if set(registered_pkgs.keys()) != actual_pkgs:
        missing = sorted(actual_pkgs - set(registered_pkgs.keys()))
        extra = sorted(set(registered_pkgs.keys()) - actual_pkgs)
        fail(f"package set mismatch: missing={missing}, extra={extra}")

    ci_jobs = parse_ci_jobs()
    for name, p in registered_pkgs.items():
        if p["level"] not in VALID_LEVELS:
            fail(f"invalid level for package {name}: {p['level']}")
        if p.get("ci_job") not in ci_jobs:
            fail(f"package {name} references unknown CI job {p.get('ci_job')!r} (known: {sorted(ci_jobs)})")

    tm_claims = parse_threat_model_claims()
    claim_ids = [c["id"] for c in data.get("claims", [])]
    if claim_ids != tm_claims:
        fail(f"claims mismatch against docs/threat-model.md: expected {tm_claims}, got {claim_ids}")

    for c in data["claims"]:
        if c["level"] not in VALID_LEVELS:
            fail(f"invalid level for claim {c['id']}: {c['level']}")
        scoped_printed = set()
        for pkg in c["packages"]:
            if pkg not in registered_pkgs:
                fail(f"claim {c['id']} cites unknown package {pkg}")
            scoped_printed.update(stats[pkg]["printed"])
        if c["level"] in {"L1", "L2", "L3", "L4"} and not c["theorems"]:
            fail(f"claim {c['id']} has level {c['level']} but lists no theorems")
        for t in c["theorems"]:
            if t not in scoped_printed:
                fail(f"claim {c['id']} cites theorem {t} not found in its listed packages {c['packages']}")

    ep_ids = [e["id"] for e in data.get("entrypoints", [])]
    if ep_ids != REQUIRED_ENTRYPOINTS:
        fail(f"entrypoints mismatch: expected {REQUIRED_ENTRYPOINTS}, got {ep_ids}")

    for ep in data["entrypoints"]:
        if ep["level"] not in VALID_LEVELS:
            fail(f"invalid level for entrypoint {ep['id']}: {ep['level']}")
        scoped_printed = set()
        for pkg in ep["packages"]:
            if pkg not in registered_pkgs:
                fail(f"entrypoint {ep['id']} cites unknown package {pkg}")
            scoped_printed.update(stats[pkg]["printed"])
        if ep["level"] in {"L1", "L2", "L3", "L4"} and not ep["theorems"]:
            fail(f"entrypoint {ep['id']} has level {ep['level']} but lists no theorems")
        for t in ep["theorems"]:
            if t not in scoped_printed:
                fail(f"entrypoint {ep['id']} cites theorem {t} not found in its listed packages {ep['packages']}")

    rendered = render_markdown(data, stats)
    if args.write:
        DOC_PATH.write_text(rendered, encoding="utf-8")
        print(f"Wrote {DOC_PATH.relative_to(ROOT)} ({len(stats)} packages, {len(data['claims'])} claims).")
    else:
        if not DOC_PATH.is_file() or DOC_PATH.read_text(encoding="utf-8") != rendered:
            fail("docs/verification-coverage.md is out of date; run check-coverage.py --write")
        print(
            f"Verified coverage matrix: {len(stats)} packages, "
            f"{sum(s['files'] for s in stats.values())} files, "
            f"{sum(s['theorems'] for s in stats.values())} theorems, "
            f"{len(data['claims'])} claims, {len(data['entrypoints'])} entry points, 0 sorry."
        )


if __name__ == "__main__":
    main()
