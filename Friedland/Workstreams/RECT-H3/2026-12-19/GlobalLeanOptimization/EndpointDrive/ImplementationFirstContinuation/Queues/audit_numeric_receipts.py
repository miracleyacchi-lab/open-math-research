#!/usr/bin/env python3
"""Verify G29 chronological coverage, exact source hashes and arithmetic receipts.

Read-only. Does not run Lean or promote any arithmetic receipt to physical rank.
Run with the directory containing BATCH-MANIFEST.jsonl, src/, and log/.
Imported historical receipts are reported separately from new, local receipts.
"""
import argparse, collections, hashlib, json, pathlib, re
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("work", type=pathlib.Path)
p.add_argument("--verify-all-sources", action="store_true")
p.add_argument("--historical-src", type=pathlib.Path)
args = p.parse_args()
w = args.work
ends = dict(zip(("010", "011", "230", "231", "450", "451", "670", "671"),
                (2082, 2084, 2060, 2056, 1922, 1920, 1614, 1618)))
groups = collections.defaultdict(list)
mods = set()
for line in (w / "BATCH-MANIFEST.jsonl").read_text().splitlines():
    row = json.loads(line)
    m = row["module"]
    if m in mods or not re.fullmatch(r"[A-Za-z0-9_]+", m):
        raise ValueError(f"bad or duplicate module: {m}")
    mods.add(m)
    groups[row["residue"]].append(row)
if set(groups) != set(ends):
    raise ValueError("wrong residue set")
grand = collections.Counter()
for residue, rows in sorted(groups.items()):
    i = 0
    totals = collections.Counter()
    for r in sorted(rows, key=lambda r:r["start"]):
        m = r["module"]
        sha, steps = r["sha256"], r["steps"]
        if i != r["start"] or not 0 < steps <= 8 and not (m == "G29Temporal32At8_01L" and i == 8 and steps == 32):
            raise ValueError(f"{m}: gap, overlap or wrong batch size at {i}")
        i += steps
        history = r["status"] == "K-arithmetic"
        receipt = w / "log" / (m + ".accepted")
        if not re.fullmatch(r"[0-9a-f]{64}", sha):
            raise ValueError(f"{m}: invalid SHA-256")
        if receipt.is_file() or args.verify_all_sources:
            source = w / "src" / (m + ".lean")
            if not source.is_file() and history and args.historical_src is not None:
                source = args.historical_src / (m + ".lean")
            if hashlib.sha256(source.read_bytes()).hexdigest() != sha:
                raise ValueError(f"{m}: source SHA-256 mismatch")
        if history:
            totals["historical_arithmetic_K"] += 1
        elif receipt.is_file():
            if receipt.read_text().strip() != sha:
                raise ValueError(f"{m}: accepted SHA-256 mismatch")
            for stage in ("strict", "kernel"):
                report = (w / "log" / (m + "." + stage)).read_text()
                if not re.search(r"\bexit=0\s*$", report):
                    raise ValueError(f"{m}: {stage} did not report success")
            totals["new_arithmetic_K"] += 1
        else:
            totals["pending_arithmetic"] += 1
    if i != ends[residue]:
        raise ValueError(f"{residue}: endpoint {i} is not {ends[residue]}")
    print(residue, "moments", i, dict(totals))
    grand.update(totals)
print(sum(ends.values()), "moments;", len(mods), "partitions;", dict(grand))
