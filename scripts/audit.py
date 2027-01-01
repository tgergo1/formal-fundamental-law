#!/usr/bin/env python3
"""List every theorem with the way it is proved.

A theorem is *closed* when its statement has no variables: Lean then checks it by evaluating
the definitions, so it certifies a computation about the model. It is *general* when it
quantifies over something (a house size, a vote, a reading, any content).

usage: audit.py            -> table on stdout
       audit.py --json     -> docs/data/audit.json
"""
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
START = re.compile(r"^\s*(?:private\s+)?theorem\s+([A-Za-z0-9_.']+)(.*)$")
STOP = re.compile(r"^\s*(?:/--|/-!|theorem |private theorem |def |structure |inductive |instance |"
                  r"abbrev |namespace |end |section|#print|open |variable |deriving )")


def theorems():
    out = []
    for path in sorted(glob.glob(os.path.join(ROOT, "FundamentalLaw", "**", "*.lean"), recursive=True)):
        rel = os.path.relpath(path, ROOT).replace(os.sep, "/")
        lines = open(path, encoding="utf-8").read().split("\n")
        i = 0
        while i < len(lines):
            m = START.match(lines[i])
            if not m:
                i += 1
                continue
            j = i + 1
            while j < len(lines) and not STOP.match(lines[j]):
                j += 1
            text = "\n".join(lines[i:j])
            head, sep, proof = text.partition(":=")
            sig = head[head.index(m.group(1)) + len(m.group(1)):]
            # binders before the colon, or a quantifier in the statement
            depth, k = 0, 0
            while k < len(sig) and not (sig[k] == ":" and depth == 0):
                depth += sig[k] in "([{"
                depth -= sig[k] in ")]}"
                k += 1
            binders, stmt = sig[:k].strip(), sig[k + 1:]
            general = bool(binders) or bool(re.search(r"[∀∃]", stmt))
            tactics = sorted(set(re.findall(r"\b(decide|rfl|omega|simp|simp_all|induction|cases|rcases|"
                                            r"intro|exact|constructor|refine|by_cases|funext|native_decide|"
                                            r"sorry)\b", proof)))
            kernel = "+kernel" in proof
            out.append({"name": m.group(1), "file": rel, "line": i + 1, "general": general,
                        "tactics": tactics, "kernel": kernel,
                        "lines": len([l for l in proof.split("\n") if l.strip()])})
            i = j
    return out


def kind(t):
    if not t["general"]:
        return "computed"
    if "induction" in t["tactics"]:
        return "induction"
    return "general"


if __name__ == "__main__":
    ts = theorems()
    for t in ts:
        t["kind"] = kind(t)
    if "--json" in sys.argv:
        p = os.path.join(ROOT, "docs", "data", "audit.json")
        json.dump(ts, open(p, "w", encoding="utf-8"), indent=1)
        open(p, "a").write("\n")
    by = {}
    for t in ts:
        by.setdefault(t["kind"], []).append(t)
    print(len(ts), {k: len(v) for k, v in by.items()})
    if "--list" in sys.argv:
        for t in ts:
            print(f"{t['kind'][:4]} {os.path.basename(t['file'])[:-5]:13} {t['name']:50} {t['lines']:2} {' '.join(t['tactics'])}")
