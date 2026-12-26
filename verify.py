#!/usr/bin/env python3
"""Check the public files, audit saved evidence, or compare a new kernel inventory."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import argparse
import csv
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"
TABLES = {"modules.tsv", "integrations.tsv", "theorems.tsv", "checks.tsv",
          "inputs.tsv", "intermediates.tsv", "paper_roots.tsv"}

def require(test, reason):
    if not test:
        raise SystemExit("FAILED: " + str(reason))

def ledger(name):
    files = {}
    for line in (ROOT / name).read_text(encoding="utf-8").splitlines():
        digest, sep, path = line.partition("  ")
        require(sep and re.fullmatch(r"[0-9a-f]{64}", digest), name)
        target = ROOT / path
        require(not Path(path).is_absolute() and ".." not in Path(path).parts and
                target.resolve().is_relative_to(ROOT) and path not in files and
                target.is_file() and not target.is_symlink(), path)
        require(sha256(target.read_bytes()).hexdigest() == digest, path + " checksum")
        files[path] = digest
    return files

def rows(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as source:
        return list(csv.DictReader(source, delimiter="\t"))

def check_inputs():
    public = ledger("SHA256SUMS")
    sources = ledger("sources.sha256")
    lean = {f.name for f in ROOT.glob("*.lean")}
    expected = {"IsingGraphBalls_B%02d.lean" % i for i in [*range(1,9),10,*range(16,32)]}
    expected.update("Integration%d.lean" % i for i in range(21,32))
    expected.add("Inventory31.lean")
    require(lean == expected, "Lean source set")
    require(set(sources) == lean | {"lean-toolchain", "mathlib-manifest.json",
             "upstream.tsv", "upstream-sources.tsv"}, "build inputs")
    core = set(sources) | {"audit31.py","compile.sh","replay.sh","verify.py","paper.tsv",
           "expectations.tsv","signatures.tsv","sources.sha256","README.md","PAPER.md"}
    core.update(str(f.relative_to(ROOT)) for f in EVIDENCE.rglob("*") if f.is_file())
    require(core <= set(public), "missing public checksums")
    require(not any(k.endswith((".olean", ".ilean", ".so", ".dylib")) for k in public),
            "compiled input")
    require({f"{k} {v} OK" for k,v in sources.items()} ==
            set((EVIDENCE/"logs/sources.txt").read_text().splitlines()), "input provenance")
    require((ROOT/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Lean toolchain")
    upstream = rows("upstream.tsv")
    commits = {r["package"]:r["revision"] for r in upstream}
    manifest = json.loads((ROOT/"mathlib-manifest.json").read_text())
    expected = {item["name"]:item["rev"] for item in manifest["packages"]}
    expected["mathlib"] = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
    require(commits == expected and len(upstream) == 9, "dependency pins")
    paths = rows("upstream-sources.tsv")
    totals = Counter(r["package"] for r in paths)
    require(totals == {r["package"]:int(r["lean_files"]) for r in upstream},
            "upstream file totals")
    require(len({(r["package"],r["file"]) for r in paths}) == len(paths) == 10187,
            "upstream member count")
    for r in paths:
        path = Path(r["file"])
        require(not path.is_absolute() and ".." not in path.parts and
                re.fullmatch(r"[0-9a-f]{64}",r["sha256"]), path)
    print(f"Checked {len(public)} public checksums, {len(lean)} Lean files and dependency pins.", flush=True)

def compare_tables(work):
    require({f.name for f in work.glob("*.tsv")} == TABLES, "audit table set")
    for name in sorted(TABLES):
        require((EVIDENCE/name).read_bytes() == (work/name).read_bytes(), name + " differs")
    print(f"Matched {len(TABLES)} tables byte for byte.")

def inventory(directory):
    records = json.loads((directory/"inventory.json").read_text(encoding="utf-8"))
    normalized = {r["name"]:{k:sorted(v) if isinstance(v,list) else v
                             for k,v in r.items()} for r in records}
    require(len(normalized) == len(records) == 4522, "inventory count or duplicate names")
    return normalized

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--hash-only", action="store_true", help="check integrity and version pins")
    group.add_argument("--compare", type=Path, metavar="DIR", help="compare the outputs from replay.sh")
    args = parser.parse_args()
    check_inputs()
    if args.hash_only:
        return
    stored = inventory(EVIDENCE)
    if args.compare:
        compare_tables(args.compare)
        require(stored == inventory(args.compare), "inventory differs")
        print("Matched names, types, references and axiom sets against the saved inventory.")
        return
    with tempfile.TemporaryDirectory(prefix="graph-balls-") as tmp:
        work = Path(tmp)
        for f in [*ROOT.glob("*.lean"), EVIDENCE/"inventory.json"]:
            shutil.copyfile(f,work/f.name)
        shutil.copytree(EVIDENCE/"logs",work/"logs")
        subprocess.run([sys.executable, str(ROOT/"audit31.py"), str(work)],
                       env={**os.environ,"PYTHONUTF8":"1"}, check=True)
        compare_tables(work)
    print("Saved evidence checked without invoking Lean. For a fresh kernel replay, use replay.sh.")

if __name__ == "__main__":
    main()
