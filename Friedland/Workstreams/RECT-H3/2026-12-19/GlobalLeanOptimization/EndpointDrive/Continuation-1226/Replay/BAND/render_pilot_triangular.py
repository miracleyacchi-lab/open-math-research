"""Compile the pinned numerical triangular candidate to literal Lean factors.

Not a verifier: final certification also requires the physical readback,
the triangular product, and independent checking. A separate guard runs Lean.
"""
import hashlib
import json
from pathlib import Path
import sys

src, out = map(Path, sys.argv[1:3])
data = src.read_bytes()
r = json.loads(data)
assert hashlib.sha256(data).hexdigest() == "6e749a58c46b0a9194bce24ce24f837606af9d0f9e1b3079a7b6af1ab0c60abb"
n = r['dimension']
assert n == 135 and r['field'] == 1009 and r['permutation'] == list(range(n))
lo, up = iter(r['lower_left_row_major']), iter(r['upper_row_major'])
rawls = [[next(lo) if j<i else (1 if j==i else 0) for j in range(n)] for i in range(n)]
rawus = [[next(up) if j>=i else 0 for j in range(n)] for i in range(n)]
assert all(rawus[i][i] == r['U_diagonal'][i] for i in range(n))
assert all(0 <= x < 1009 for t in (rawls, rawus) for row in t for x in row)
def lean_array(xs):
    return '#[' + ', '.join(str(x) for x in xs) + ']'
header = """import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
open Matrix
set_option maxRecDepth 3500

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
"""
s = header
for label, rows in [('Lower', rawls), ('Upper', rawus)]:
    # Structural zeros are proved from index guards, not from the literal data.
    names = []
    for i, row in enumerate(rows):
        name = f'pairPivot{label}Row{i}1200'
        names.append(name)
        s += f'private def {name} : Array Nat := {lean_array(row)}\n'
    s += f'def pairPivot{label}Tape1200 : Array (Array Nat) := #[\n  '
    s += ',\n  '.join(names) + '\n]\n'
s += "def pairPivotUpperDiagTape1200 : Array Nat := " + lean_array(r["U_diagonal"]) + "\n"
s += """
def pairPivotLower1200 : Matrix (Fin 135) (Fin 135) (ZMod 1009) :=
  fun i j => if j < i then ((pairPivotLowerTape1200.getD i.val #[]).getD j.val 0 : ZMod 1009)
    else if i = j then 1 else 0

def pairPivotUpperDiag1200 (i : Fin 135) : ZMod 1009 :=
  (pairPivotUpperDiagTape1200.getD i.val 0 : ZMod 1009)

def pairPivotUpper1200 : Matrix (Fin 135) (Fin 135) (ZMod 1009) :=
  fun i j => if j < i then 0
    else if i = j then pairPivotUpperDiag1200 i
    else ((pairPivotUpperTape1200.getD i.val #[]).getD j.val 0 : ZMod 1009)

theorem pair_pivot_lower_triangular1200 : pairPivotLower1200.IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp [pairPivotLower1200, not_lt_of_ge hij.le, hij.ne]

theorem pair_pivot_upper_triangular1200 : pairPivotUpper1200.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [pairPivotUpper1200, hij]

theorem pair_pivot_lower_diag1200 (i : Fin 135) : pairPivotLower1200 i i ≠ 0 := by
  simp [pairPivotLower1200]

private theorem pair_pivot_upper_diag_literal1200 :
    ∀ i : Fin 135, pairPivotUpperDiag1200 i ≠ 0 := by
  decide +kernel

theorem pair_pivot_upper_diag1200 (i : Fin 135) : pairPivotUpper1200 i i ≠ 0 := by
  simpa only [pairPivotUpper1200, lt_irrefl, if_false, if_true, if_pos rfl] using
    pair_pivot_upper_diag_literal1200 i

#print axioms pair_pivot_lower_triangular1200
#print axioms pair_pivot_upper_triangular1200
#print axioms pair_pivot_lower_diag1200
#print axioms pair_pivot_upper_diag1200
end RectangularH3.LowDeficit.BAND
"""
out.write_text(s, encoding='utf8')
