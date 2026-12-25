"""Remove nested Lean comments and string contents for source checks."""

import re

CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:\\.|[^'\\])'")
RAW_STRING = re.compile(r'''(?<![\w'])r(#*)"''')


def strip_lean_comments(text: str, *, mask_strings=True) -> list[tuple[int, str]]:
    """Return (line_no, code_without_comments) lines for Lean 4 files."""
    out = []
    block_depth = 0
    in_str = False
    raw_end = None
    # Unicode separators inside a Lean line comment do not end it.
    lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    if lines[-1] == "":
        lines.pop()
    for lineno, raw in enumerate(lines, 1):
        if not (in_str or raw_end or block_depth) and '"' not in raw and "--" not in raw and "/-" not in raw:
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
            if raw_end:
                end = raw.find(raw_end, i)
                if end == -1:
                    if not mask_strings:
                        buf.append(raw[i:])
                    break
                end += len(raw_end)
                if not mask_strings:
                    buf.append(raw[i:end])
                i = end
                raw_end = None
                continue
            if in_str:
                start = i
                if raw[i] == "\\" and i + 1 < n:
                    i += 2
                elif raw[i] == '"':
                    in_str = False
                    i += 1
                else:
                    i += 1
                if not mask_strings:
                    buf.append(raw[start:i])
                continue
            if raw[i] == "'" and (literal := CHAR_LITERAL.match(raw, i)):
                buf.append(literal.group())
                i = literal.end()
            elif raw[i] == "r" and (opener := RAW_STRING.match(raw, i)):
                raw_end = '"' + opener.group(1)
                buf.append('""' if mask_strings else opener.group())
                i = opener.end()
            elif raw[i] == '"':
                in_str = True
                buf.append('""' if mask_strings else '"')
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
