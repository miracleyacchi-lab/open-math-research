"""Generate physical row-selection receipts, without repeating certified rank tests."""
import json
from pathlib import Path
import sys

root = Path(sys.argv[1])
all_cases = json.loads((root / "generated/fivecore.json").read_text())
template = (root / "src/FiveCoreDiffAALiteralReadback.lean").read_text()
rest = template[template.index("theorem integer_readback"):].replace("  rw [he]\n  exact cotangentCharZero", "  exact he.symm ▸ cotangentCharZero")
for key, d in all_cases.items():
    if key == "diffAA":
        continue
    n, m, h = (d[k] for k in ("sourceWidth", "targetWidth", "targetDim"))
    r, s = (len(d[k]["products"]) for k in ("source", "target"))
    q = len(d["source"]["quotient"])
    assert r+q == 6*n and s+h == 6*m
    same = d["same"]
    group = "false" if same else "true"
    rows = [f".snd {u} {j}" for u in range(r) for j in range(m)]
    if same:
        rows += [f".fst {u} {i}" for u in range(r) for i in range(6)]
    for j in range(n):
        rows += [f".omitted 5 {j} {z}" for z in range(h)]
        rows += [f".chosen {i} {j} {l}" for i in range(5) for l in range(m)]
    assert len(rows) == len(d["scaledModMatrix"])
    suffix = "PackedSplit" if key in ("sameBp", "diffBpBp") else "RankZero"
    ns = key[0].upper()+key[1:]+"Physical"
    base = f"""import FiveCorePhysicalPairFinite
import FiveCore_{key}{suffix}
import Mathlib.Tactic.FinCases

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
namespace {ns}
open RectH3.Generated.FiveCore_{key}

def n : Bool → ℕ | false => {n} | true => {m}
def r : Bool → ℕ | false => {r} | true => {s}
def h : Bool → ℕ | false => {q} | true => {h}

def x : ∀ g : Bool, Fin (r g) → Fin 6 → ℤ
  | false => sourceX
  | true => targetX
def y : ∀ g : Bool, Fin (r g) → Fin (n g) → ℤ
  | false => sourceY
  | true => targetY
def Q : ∀ g : Bool, Matrix (Fin (h g)) (Fin 6 × Fin (n g)) ℤ
  | false => sourceF.submatrix id finProdFinEquiv
  | true => targetF.submatrix id finProdFinEquiv

def selected (i : Fin 6) : Prop := i.val < 5
instance (i : Fin 6) : Decidable (selected i) := inferInstanceAs (Decidable (_ < _))

def rows : Fin {len(rows)} → PhysicalPairRow 6 {n} {m} {r} {h} :=
  ![{','.join(rows)}]

def cols : Fin {r*h} ≃ Fin {r} × Fin {h} := (@finProdFinEquiv {r} {h}).symm

"""
    tail = (rest.replace("Fin 11", f"Fin {len(rows)}").replace("Fin 8", f"Fin {r*h}")
      .replace("selected 0 1", f"selected false {group}")
      .replace("actual_original_diffAA", f"actual_original_{key}").replace("DiffAAPhysical",ns))
    dest = root / "src" / f"FiveCore{key[0].upper()+key[1:]}LiteralReadback.lean"
    if dest.exists():
        raise RuntimeError(f"refusing to overwrite {dest}")
    dest.write_text(base+tail)
