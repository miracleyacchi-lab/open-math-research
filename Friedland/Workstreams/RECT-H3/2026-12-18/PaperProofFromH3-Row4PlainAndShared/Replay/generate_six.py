#!/usr/bin/env python3
"""Generate typed data and bounded checks only. Every geometry proof
is imported from PlainChecker152 and PlainGeometry151."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ap=argparse.ArgumentParser()
ap.add_argument("repo",type=Path)
ap.add_argument("--out",type=Path,default=Path("."))
args=ap.parse_args()
repo=str(args.repo.resolve())
out=args.out.resolve()
replay=str(Path(__file__).resolve().with_name("replay_packets.py"))
packets=subprocess.check_output([sys.executable,replay,repo],text=True)
triples=[]
for line in packets.splitlines():
    p=json.loads(line)
    a,b,c=p["a"],p["b"],p["c"]
    if (a,b,c)==(19,65,87):
        continue
    name=f"Plain{a}x{b}x{c}Module152"
    qual=f"Case{a}_{b}_{c}"
    h=3
    declarations=f"""import PlainChecker152

/-! Pinned literal plain residual ({a},{b},{c}); typed packet data and two
row-wise finite predicates. All geometry is an import. -/
namespace RectangularH3.SmallWide.{qual}
open RectangularH3.SmallWide.PlainChecker152 RectangularH3.EarlyTransport46

def row (i : Fin {a}) : Array (Option (Fin {a}) × ℕ) :=
  match i.val with
@@ROWS@@
  | _ => #[]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem owner_checked (i : Fin {a}) : ownerOK row {b} {c} {h} i = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem receiver_checked (g : Fin {a}) : receiverOK row {b} {c} {h} g = true := by
  fin_cases g <;> decide +kernel

theorem grid : GridSpan {a} {b} {c} (expected {a} {b} {c}) :=
  grid_of_plain_decisions row (by decide) (by decide) (by decide) (by decide) {h}
    owner_checked receiver_checked

#print axioms grid
end RectangularH3.SmallWide.{qual}
"""
    dat=subprocess.check_output([sys.executable,replay,repo,"--target","table",
        "--axis",str(a),"--width",str(b)],text=True)
    rows=[l.strip().rstrip(",") for l in dat.splitlines()]
    assert len(rows)==a
    assert all(l.startswith("#[") and l.endswith("]") for l in rows)
    declarations=declarations.replace("@@ROWS@@","\n".join(f"  | {i} => {l}" for i,l in enumerate(rows)))
    (out/(name+".lean")).write_text(declarations,encoding="utf-8")
    triples.append((a,b,c,name,qual))
assert len(triples)==6
order=["PlainChecker152"]+[p[3] for p in triples]+["PlainSeven152"]
concat=["import PlainPilot151"]+["import "+p[3] for p in triples]
goals=[(19,65,87,"PlainPilot151.grid_plain_19_65_87")]+[(a,b,c,f"{qual}.grid") for (a,b,c,_,qual) in triples]
concat.extend(["","/-! Complete strict-and-kernel endpoint for the seven archived plain residuals. -/",
    "namespace RectangularH3.SmallWide","open RectangularH3.EarlyTransport46",
    "def plainResiduals152 : List (ℕ × ℕ × ℕ) := ["+
    ", ".join(f"({a},{b},{c})" for (a,b,c,_) in goals)+"]",
    "",
    "theorem grid_of_plain_residual152 {a b c : ℕ} (h : (a,b,c) ∈ plainResiduals152) :",
    "    GridSpan a b c (expected a b c) := by",
    "  simp only [plainResiduals152,List.mem_cons,List.not_mem_nil,or_false] at h",
    "  rcases h with "+" | ".join(["h"]*len(goals)),
])
for (_,_,_,q) in goals:
    concat.extend(["  · cases h",f"    exact {q}"])
concat.extend(["","#print axioms grid_of_plain_residual152","end RectangularH3.SmallWide",""])
(out/"PlainSeven152.lean").write_text("\n".join(concat),encoding="utf-8")
(out/"case-order.txt").write_text("\n".join(order)+"\n",encoding="utf-8")
