#!/usr/bin/env python3
"""Emit one official cut only after the endpoint theorem has a sealed receipt."""
import argparse
import hashlib
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("kind", choices=("band", "d8", "g29"))
p.add_argument("module")
p.add_argument("theorem")
p.add_argument("receipt", type=Path)
p.add_argument("stage", type=Path)
p.add_argument("destination", type=Path)
p.add_argument("--root-module", default="OfficialAfterA17FifthD9AndD71104")
p.add_argument("--root-theorem", default="official_after_a17_fifth_d9_and_d7_1104")
p.add_argument("--scope", default="scopeAfterA17FifthD9AndD71104")
a = p.parse_args()
for ident in (a.module, a.theorem, a.root_module, a.root_theorem, a.scope):
    if not all(s and s.replace("_", "a").isalnum() for s in ident.split(".")):
        p.error("invalid Lean identifier")
names = set()
checks = {}
for line in a.receipt.read_text().splitlines():
    h, file = line.split(maxsplit=1)
    f = a.stage / file.lstrip("*")
    if hashlib.sha256(f.read_bytes()).hexdigest() != h:
        p.error(f"receipt mismatch for {file}")
    names.add(f.name)
    for phase in ("strict", "kernel"):
        if f.name in (a.module+"."+phase, a.module+"."+phase+".log"):
            log = f.read_text()
            if any(x in log for x in ("sorryAx", "Lean.ofReduceBool", "native_decide")):
                p.error(f"nonstandard checking path in {f.name}")
            if not any(x in log for x in ('"exit": 0', '"exit":0')):
                p.error(f"no successful exit in {f.name}")
            checks[phase] = f.name
if set(checks) != {"strict", "kernel"} or not {a.module+".lean", a.module+".olean"} <= names:
    p.error("receipt does not seal the designated endpoint")
title, aa, b, left, right, rank, name = {
    "band": ("Band", 13, 13, 92, 95, 135, "band"),
    "d8": ("D8", 13, 38, 369, 375, 437, "d8"),
    "g29": ("G29", 25, 47, 75, 75, 608, "g29"),
}[a.kind]
plateau = ("G29PilotScope1703" if a.kind == "g29" else "CoordinateEndpointRanks1552")
if a.kind == "g29":
    hplateau = "(g29_fixed_rank_iff_1703 c).mpr (by omega)"
else:
    hplateau = f"({name}_coordinate_rank_iff_1552 c).mpr ⟨hl,hu⟩"
if a.destination.exists():
    p.error("refusing to overwrite a source")
# Endpoint receipt remains the only authorization to generate a consumer.
# The B/D8 scope syntax is unchanged apart from the fresh declaration suffix.
a.destination.write_text(f"""import {a.root_module}
import {plateau}
import {a.module}

namespace RectangularH3.Backwards107

def coordinate{title}Hit1703 (a b c : ℕ) : Prop :=
  a = {aa} ∧ b = {b} ∧ {left} ≤ c ∧ c ≤ {right}

theorem valid_coordinate_{name}_1703 : Valid coordinate{title}Hit1703 := by
  intro a b c _ h
  rcases h with ⟨rfl,rfl,hl,hu⟩
  have hgrid : GridSpan {aa} {b} {right} {rank} := {a.theorem}
  exact case3a_from_fixed_rank_endpoint hu
    ({hplateau}) hgrid

abbrev scopeAfterCoordinate{title}1703 := afterHit {a.scope} coordinate{title}Hit1703

theorem official_after_coordinate_{name}_1703 :
    H3Exact ↔ Ends scopeAfterCoordinate{title}1703 :=
  {a.root_theorem}.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_coordinate_{name}_1703)).trans all_iff_ends)

#print axioms valid_coordinate_{name}_1703
#print axioms official_after_coordinate_{name}_1703
end RectangularH3.Backwards107
""", encoding="utf-8")
