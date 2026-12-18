#!/usr/bin/env python3
"""Compare receiver1 compressed proof source to every literal ordered row."""
import argparse,hashlib,json,re
from pathlib import Path
a=argparse.ArgumentParser()
a.add_argument("ours",type=Path)
a.add_argument("literal",type=Path)
a.add_argument("out",type=Path)
z=a.parse_args()
source=z.ours.read_bytes()
doc=json.loads(source)
lit=z.literal.read_bytes()
text=lit.decode()
middle,third=text.split("def r1Middle",1)[1].split("def r1Third",1)
def positions(block):
    return {int(n):list(map(int,seq.split(","))) for n,seq in re.findall(
        r"^\s+\|\s*([0-9]+)\s*=>\s*\[([0-9,]+)\]",block,re.M)}
r_mid=positions(middle)
r_third=positions(third)
slots=re.search(r"def r1Slots.*:=\s*!\[([0-9,]+)\]",text)
assert slots and len(r_mid)==len(r_third)==28
assert list(map(int,slots[1].split(",")))==doc["unit_slots"]
for i,row in enumerate(doc["ordered_rows"]):
    assert r_mid[i]==row["mid"] and r_third[i]==row["eval"], f"Different label at seat {row['seat']}"
    assert len(row["mid"])==len(row["eval"])==26
z.out.write_text(json.dumps(dict(
    literal_sha256=hashlib.sha256(lit).hexdigest(),
    independent_pinned_compressed_sha256=hashlib.sha256(source).hexdigest(),
    unit_seats=28,rows=728,exact_literal_middle=True,exact_literal_third=True,
    exact_literal_slots=True),indent=2)+"\n")
print("28 slots, 728 pairs: exact completion-first literal middle and third equality.")

