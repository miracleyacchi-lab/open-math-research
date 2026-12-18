#!/usr/bin/env python3
"""Independent exact receipt reading for the three newly formalized seats."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

receipt = Path(sys.argv[1]).read_bytes()
assert sha256(receipt).hexdigest() == "ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
d = json.loads(receipt)
assert (d["a"],d["b"],d["c"],d["rank"]) == (15,66,118,593)
segmented = Path(sys.argv[2]).read_text()
digits = list(map(int, re.search(r"\| ⟨0,_⟩ => #\[([0-9,]+)\]", segmented).group(1).split(",")))
assert len(digits) == 38
used = set()
for t in range(3):
    seat = 25+t
    x = d["receivers"][0]["slots"][seat]
    assert d["receivers"][0]["g"] == 0 and d["receivers"][0]["K"] == 27
    dt, st = x["tickets"]
    assert dt["owner"] == 12 and dt["eval"] == 495+t
    assert dt["pure"] == list(range(495, 495+t))
    comb = dt["combination"]
    assert comb["core"] == list(range(474, 488))
    assert comb["earlier"] == list(range(488, 495+t))
    assert comb["dimension"] == 6-t
    assert st["owner"] == 13 and st["eval"] == 549+t and st["combination"] is None
    assert st["pure"] == [i for i in range(538, 553) if i != st["eval"]]
    assert x["completion"] == list(range(385+5*t,390+5*t))
    zs = [dt["eval"],st["eval"],*x["completion"]]
    assert not used.intersection(zs)
    used.update(zs)
    assert [j for j in range(593) if digits[j//16] // 64**(j%16) % 64 == seat] == sorted(zs)
    assert len(dt["pure"])+1+comb["dimension"]+len(st["pure"])+1+len(x["completion"]) == 27
    print(f"seat={seat}: donor={dt['eval']}, successor={st['eval']}, earlier_pure={dt['pure']}, survivor_frame_positions={list(range(7+t,13))}, completion={x['completion']}")
