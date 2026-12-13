"""Reproduce the compact RECT dependency slice from original declarations.

Run from a checkout root with pinned Mathlib available. Builds only local
groups in a new directory. Never alters the original Lean sources.
"""
from collections import defaultdict
import hashlib
import itertools
import json
from pathlib import Path
import shutil
import subprocess
import sys

PACKAGE = Path(__file__).resolve().parent
GROUPS = ("RectKnown", "RectRest", "RectTail")


def prepare(out):
    files = list(json.loads((PACKAGE / "slices.json").read_text()))
    boundaries = [0] + [next(i for i, x in enumerate(files) if Path(x).stem == s)
                        for s in ("PoleQuartic", "DenseInverseLift")] + [len(files)]
    offsets = {}
    for j, group in enumerate(GROUPS):
        lines = ["import " + (GROUPS[j-1] if j else "Mathlib"),
                 "set_option autoImplicit false"]
        offsets[group] = {}
        for path in files[boundaries[j]:boundaries[j+1]]:
            source = Path(path).read_text().splitlines()
            lines.append("section")
            offsets[group][path] = (len(lines), len(source))
            lines.extend("" if t.startswith("import ") else t for t in source)
            lines.extend(["", "end"])
        (out/(group+".lean")).write_text("\n".join(lines)+"\n")
    shutil.copyfile(PACKAGE/"Trace.lean", out/"Trace.lean")
    return offsets


def build(out):
    import os
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out)+os.pathsep+env.get("LEAN_PATH", "")
    for mod in (*GROUPS, "Trace"):
        with (out/(mod+".log")).open("w") as log:
            subprocess.run(["lean", "-j2", "-DwarningAsError=true",
                            "-o", mod+".olean", mod+".lean"], cwd=out,
                           stdout=log, stderr=subprocess.STDOUT, env=env, check=True)
        if mod != "Trace":
            subprocess.run(["leanchecker", mod], cwd=out, env=env, check=True)


def extract(trace, offsets):
    entries = defaultdict(set)
    for line in trace.splitlines():
        if line.startswith(("ALL ", "RANGE ")):
            label, group, lo, hi, name = line.split(maxsplit=4)
            entries[group, label].update(range(int(lo), int(hi)+1))
    out = {}
    for group, table in offsets.items():
        used = entries[group, "RANGE"]
        declared = entries[group, "ALL"]
        if not used or not declared or not used <= declared:
            raise ValueError("incomplete trace for "+group)
        excluded = declared-used
        for path, (off, count) in table.items():
            drop = sorted(n-off for n in excluded if off < n <= off+count)
            ranges = []
            for _, seq in itertools.groupby(enumerate(drop), lambda x:x[1]-x[0]):
                v = list(seq)
                ranges.append([v[0][1], v[-1][1]])
            out[path] = [hashlib.sha256(Path(path).read_bytes()).hexdigest(), ranges]
    return out


if __name__ == "__main__":
    work = Path(sys.argv[1]).resolve()
    work.mkdir(parents=True, exist_ok=False)
    table = prepare(work)
    build(work)
    result = extract((work/"Trace.log").read_text(), table)
    (work/"candidate.json").write_text(json.dumps(result,indent=1)+"\n")
    if result != json.loads((PACKAGE/"slices.json").read_text()):
        raise SystemExit("Slice changed. Inspect the candidate before using it.")
    print("Matched stored declaration ranges. Recheck the condensed file separately.")
