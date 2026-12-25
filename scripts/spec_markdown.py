"""Markdown headings and tables used by the specification checkers."""


def _headings(lines, prefix):
    out, name = {}, None
    for line in lines:
        if line.startswith(prefix):
            name = line[len(prefix):].strip()
            out[name] = []
        elif name is not None:
            out[name].append(line)
    return out


def sections(text):
    """Map each '## ' heading to the lines under it, up to the next one."""
    return _headings(text.splitlines(), "## ")


def subsections(lines):
    """Map each '### ' heading inside a section to its lines."""
    return _headings(lines, "### ")


def table_after(lines, label):
    """The first Markdown table after the line that starts with `label`, as
    (header, rows); None if the label or the table is missing."""
    start = next((i for i, line in enumerate(lines) if line.startswith(label)), None)
    if start is None:
        return None
    block = []
    for line in lines[start + 1:]:
        if line.startswith("|"):
            block.append([c.strip() for c in line.strip().strip("|").split("|")])
        elif block or line.startswith("**") or line.startswith("#"):
            break
    if len(block) < 3:
        return None
    header = block[0]
    return header, [dict(zip(header, cells)) for cells in block[2:]]
