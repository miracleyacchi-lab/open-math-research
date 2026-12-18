#!/usr/bin/env python3
"""Encode fixed real slot receipts in 16-entry radix-64 blocks.

Reads both the independent pinned JSON receipt and existing packed Lean string.
Checks the original bytes, the encoded data, and all 8,895 decoded slots.
No rank calculations and no external side effects.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

PILOT = (15, 66, 118, 593)
PILOT_SHA256 = "ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
PIN = "1660eff1a996e3ec08a68beabc19a621409667b0"
BLOCK = 16
RADIX = 64
SEAT09 = [*range(147, 159), 529]
def sha(s):
    return hashlib.sha256(s).hexdigest()

p = argparse.ArgumentParser()
p.add_argument("receipt", type=Path)
p.add_argument("original", type=Path)
p.add_argument("lean_out", type=Path)
p.add_argument("report", type=Path)
a = p.parse_args()
receipt_bytes = a.receipt.read_bytes()
assert sha(receipt_bytes) == PILOT_SHA256, "wrong pilot receipt"
d = json.loads(receipt_bytes)
assert (d["a"], d["b"], d["c"], d["rank"]) == PILOT and d["commit"] == PIN
old_bytes = a.original.read_bytes()
old = dict((int(i), json.loads(s)) for i, s in re.findall(
    r'\|\s*⟨([0-9]+),_\⟩\s*=>\s*("(?:\\.|[^"\\])*")', old_bytes.decode()
))
assert len(old) == 15
lean = '''import SplitPilotThird159

namespace RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
noncomputable section

/-- Each natural encodes sixteen consecutive physical marks, little
endian in radix 64. The last block may be short. The table comes from
the original fixed receipt, not from a new slot allocation. -/
def thirdBlocks : Fin 15 → Array ℕ
'''
digests = []
total = Counter()
for rr in d["receivers"]:
    g = rr["g"]
    assert g == len(digests)
    assert len(rr["slots"]) == rr["e"] and 0 < rr["e"] < RADIX
    values = [0 for _ in range(593)]
    occupied = set()
    totals = Counter()
    for slot, record in enumerate(rr["slots"]):
        physical = [t["eval"] for t in record["tickets"]] + record["completion"]
        assert len(physical) == len(set(physical))
        for label in physical:
            assert 0 <= label < 593 and label not in occupied
            occupied.add(label)
            values[label] = slot
        totals["occupied"] += len(physical)
    assert len(occupied) == rr["reserved"] + rr["ordinary_completion"]
    old_digits = [ord(c) - 65 for c in old[g]]
    assert old_digits == values
    blocks = [sum(x * RADIX**i for i, x in enumerate(values[start:start+BLOCK]))
              for start in range(0, len(values), BLOCK)]
    assert len(blocks) == 38
    decoded = [(blocks[i//BLOCK] // RADIX**(i % BLOCK)) % RADIX for i in range(len(values))]
    assert decoded == old_digits == values
    assert max(decoded) < rr["e"]
    if g == 0:
        assert [i for i, v in enumerate(decoded) if v == 9] == SEAT09
    digests.append(dict(receiver=g, marks=len(values), occupied=len(occupied), seats=rr["e"],
                        blocks=len(blocks), old_ascii_sha256=sha(old[g].encode("ascii"))))
    total["marks"] += len(values)
    total["blocks"] += len(blocks)
    total["occupied"] += len(occupied)
    total["seats"] += rr["e"]
    lean += f"| ⟨{g},_⟩ => #[{','.join(map(str,blocks))}]\n"
assert total["marks"] == 8895 and total["blocks"] == 570 and total["seats"] == 584
lean += '''| _ => #[]

/-- No conversion of the full ASCII string occurs. The selected small
block is read before the one-digit shift and modulus. -/
def thirdDigit (g : Fin 15) (j : Fin 593) : ℕ :=
  (thirdBlocks g)[j.val / 16]! / 64 ^ (j.val % 16) % 64

def thirdAssigned (g : Fin 15) (j : Fin 593) : Fin (width g) :=
  ⟨thirdDigit g j % width g, Nat.mod_lt _ (widthPos g)⟩

end
end RectangularH3.SmallWide.Split163
'''
a.lean_out.write_text(lean)
a.report.write_text(json.dumps(dict(paper_commit=PIN, receipt_sha256=PILOT_SHA256,
    original_lean_sha256=sha(old_bytes), segmented_lean_sha256=sha(lean.encode()),
    block=BLOCK, radix=RADIX, totals=total, receiver_summaries=digests,
    matched_all_old_and_new_bytes=True, receiver_0_seat_9=SEAT09), indent=2) + '\n')
print(f"{total['marks']} equal mark assignments in {total['blocks']} blocks; {total['seats']} seats.")

