#!/usr/bin/env python3
"""Check that every Hungarian phrase quoted in the sources occurs in the official text.

A quote is any text between double quotes that contains a Hungarian accented letter and no
common English word. It is looked for in the Lean files and in the texts of the findings and
collision notes. An ellipsis (…) splits a quote into parts that must each occur. Matching
ignores case, line breaks, footnote numbers and a trailing hyphen (a quoted stem).

The script prints every quote it could not find and exits with status 1 if there is one.
"""
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HU = re.compile(r"[áéíóöőúüűÁÉÍÓÖŐÚÜŰ]")
ENGLISH = re.compile(r"\b(the|of|and|is|an|in|to|for)\b", re.I)


def norm(s):
    s = re.sub(r"\s+", " ", s.lower())
    return s.strip(" .,;:")


def strings(node):
    if isinstance(node, str):
        yield node
    elif isinstance(node, dict):
        for v in node.values():
            yield from strings(v)
    elif isinstance(node, list):
        for v in node:
            yield from strings(v)


def main():
    src = open(glob.glob(os.path.join(ROOT, "source", "*.txt"))[0], encoding="utf-8").read()
    src = norm(re.sub(r"(?<=[\)a-záéíóöőúüű])\d{1,3}(?=\s)", "", src))
    chunks = []
    for path in sorted(glob.glob(os.path.join(ROOT, "FundamentalLaw", "*.lean"))):
        for i, line in enumerate(open(path, encoding="utf-8"), 1):
            chunks.append((f"{os.path.relpath(path, ROOT)}:{i}", line))
    for name in ("collision_notes.json", "findings.json"):
        data = json.load(open(os.path.join(ROOT, "docs", "data", name), encoding="utf-8"))
        chunks += [(f"docs/data/{name}", t) for t in strings(data)]
    total, missing = 0, []
    for where, text in chunks:
        for q in re.findall(r'"([^"]{3,200})"', text):
            if not HU.search(q) or ENGLISH.search(q):
                continue
            for part in re.split(r"…|\.\.\.", q):
                part = norm(part).rstrip("-")
                if len(part) < 3:
                    continue
                total += 1
                if part not in src:
                    missing.append((where, q))
    for where, q in missing:
        print(f"NOT IN THE TEXT  {where}  \"{q}\"")
    print(f"{total} quoted phrases checked, {len(missing)} not found")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
