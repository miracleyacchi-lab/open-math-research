#!/usr/bin/env python3
"""Check numbered owner intervals and packet data against the locked seat roster."""
import itertools
from pathlib import Path
import json
import re
import sys

receipt = json.loads(Path(sys.argv[1]).read_text())
source = Path(sys.argv[2]).read_text()
assert [receipt[k] for k in ("a","b","c","rank","offset")] == [15,66,118,593,2]
expected = {
    "m": receipt["owner_counts"],
    "p": [0]+list(itertools.accumulate(receipt["owner_counts"]))[:-1],
    "core": [x[0] for x in receipt["data"]],
    "tails": [x[1] for x in receipt["data"]],
    "mask": [x[2] for x in receipt["data"]],
}
for k,v in expected.items():
    (value,) = re.findall(r"^def "+k+r" \(i : Fin 15\) : ℕ := \(#(\[[^\n]*\]) : Array ℕ\)\[i.val\]!$", source, re.M)
    assert json.loads(value)==v,k
assert sum(expected["m"]) == 593
print("All 15 exact owner intervals, core/tail sizes and color masks match the pinned replay.")
