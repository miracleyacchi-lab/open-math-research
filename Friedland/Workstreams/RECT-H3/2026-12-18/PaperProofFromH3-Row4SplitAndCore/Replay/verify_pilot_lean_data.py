#!/usr/bin/env python3
"""Compare literal Lean seat arrays with pinned NEAR12 replay.
No geometric result is inferred from the equality of the numeric arrays."""
from pathlib import Path
import json
import re
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
lean = Path(sys.argv[2]).read_text()
assert (receipt["a"],receipt["b"],receipt["c"],receipt["rank"]) == (15,66,118,593)
for key, name in (("owner_counts", "count"), ("degree", "depth")):
    (arr,) = re.findall(r"^def " + name + r" : Array ℕ := #(\[[^\n]*\])$", lean, re.M)
    assert json.loads(arr) == receipt[key]
items = re.findall(r"^\| ⟨(\d+),_⟩ => ⟨(\d+), (\d+), #(\[[^\n]*?\]), #(\[[^\n]*?\])⟩$", lean, re.M)
assert len(items) == 15
for (g, labels, deriv, val, extra), r in zip(items, receipt["receivers"]):
    assert (int(g),int(labels),int(deriv)) == (r["g"],r["reserved"],r["derivatives"])
    d = [sum(1 + len(t["pure"]) +
             (t["combination"]["dimension"] if t["combination"] else 0)
             for t in s["tickets"]) for s in r["slots"]]
    o = [len(s["completion"]) for s in r["slots"]]
    assert json.loads(val) == d and json.loads(extra) == o
print("All 15 Lean seat summaries match the pinned replay exactly.")
