"""Remove nested Lean comments and string contents for source checks."""

import re

CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:\\.|[^'\\])'")


def strip_lean_comments(text: str) -> list[tuple[int, str]]:
    """Return (line_no, code_without_comments) lines for Lean 4 files."""
    out = []
    block_depth = 0
    in_str = False
    for lineno, raw in enumerate(text.splitlines(), 1):
        if not in_str and not block_depth and '"' not in raw and "--" not in raw and "/-" not in raw:
            out.append((lineno, raw))
            continue
        i = 0
        n = len(raw)
        buf = []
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
            if raw[i] == "'" and (literal := CHAR_LITERAL.match(raw, i)):
                buf.append(literal.group())
                i = literal.end()
            elif raw[i] == '"':
                in_str = True
                buf.append('""')
                i += 1
            elif i + 1 < n and raw[i : i + 2] == "--":
                break
            elif i + 1 < n and raw[i : i + 2] == "/-":
                buf.append(" ")
                block_depth += 1
                i += 2
            else:
                buf.append(raw[i])
                i += 1
        out.append((lineno, "".join(buf)))
    return out


def lean_code(text):
    return "\n".join(line for _, line in strip_lean_comments(text))
