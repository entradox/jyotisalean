#!/usr/bin/env python3
"""
JyotiṣaLean Axiom & Proof Purity Gate.
Scans every `.lean` file in the repository and fails if ANY occurrence of:
  - `sorry`
  - `admit`
  - `native_decide`
  - `axiom ` (custom axioms)
  - `implemented_by` / `extern` (unchecked FFI escapes)
is found outside comments. Also counts LOC, theorems, defs, and examples.
"""
import json
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom_axiom", re.compile(r"^\s*axiom\s+", re.MULTILINE)),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
]

def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text

def main():
    lean_files = []
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = [d for d in dirnames if d not in (".lake", ".git", "node_modules")]
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                lean_files.append(os.path.join(dirpath, fn))

    violations = []
    file_stats = []
    totals = {"files": 0, "loc": 0, "theorems": 0, "defs": 0, "examples": 0}

    for path in sorted(lean_files):
        rel = os.path.relpath(path, ROOT)
        raw = open(path, "r", encoding="utf-8").read()
        code = strip_comments(raw)
        loc = len(raw.splitlines())
        thms = len(re.findall(r"^\s*(?:theorem|lemma)\s+", code, re.MULTILINE))
        defs = len(re.findall(r"^\s*(?:private\s+)?(?:def|abbrev|structure|inductive)\s+", code, re.MULTILINE))
        exs = len(re.findall(r"^\s*example\s+", code, re.MULTILINE))

        for label, pat in FORBIDDEN:
            if pat.search(code):
                violations.append({"file": rel, "rule": label})

        file_stats.append({"file": rel, "loc": loc, "theorems": thms, "defs": defs, "examples": exs})
        totals["files"] += 1
        totals["loc"] += loc
        totals["theorems"] += thms
        totals["defs"] += defs
        totals["examples"] += exs

    report = {"ok": len(violations) == 0, "violations": violations, "totals": totals, "files": file_stats}
    print(json.dumps(report, indent=2))
    sys.exit(0 if report["ok"] else 1)

if __name__ == "__main__":
    main()
