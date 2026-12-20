import G29RouteLeading
import G29PivotFixtures
namespace RectangularH3.External.G29
noncomputable section
open scoped Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 15000

/-- Factor tapes hold only the strictly triangular parts. The checked pivot
sequence is inserted on the diagonal, so no separate diagonal readback is needed. -/
def leadingLowerNat01 (t : Fin 1103 → Fin 1103 → Nat) (i j : Fin 1103) : Nat :=
  if j < i then t i j else if i = j then 1 else 0

def leadingUpperNat01 (k : Fin 2) (t : Fin 1103 → Fin 1103 → Nat) (i j : Fin 1103) : Nat :=
  if i < j then t i j else if i = j then pivotDiag01 k i else 0

def leadingLower01 (t : Fin 1103 → Fin 1103 → Nat) : Matrix (Fin 1103) (Fin 1103) F01 :=
  Matrix.of (fun i j => (leadingLowerNat01 t i j : F01))

def leadingUpper01 (k : Fin 2) (t : Fin 1103 → Fin 1103 → Nat) :
    Matrix (Fin 1103) (Fin 1103) F01 :=
  Matrix.of (fun i j => (leadingUpperNat01 k t i j : F01))

theorem leading_injective_of_masked_plu (k : Fin 2)
    (ltape utape : Fin 1103 → Fin 1103 → Nat)
    (h : (ordinaryLeading01 k).submatrix (pivotRowPerm01 k) id =
      leadingLower01 ltape * leadingUpper01 k utape) :
    Function.Injective (ordinaryLeading01 k).mulVec := by
  apply RectangularH3.g29_plu_mulVec_injective (pivotRowPerm01 k) _ _ _ h
  · intro i j hij
    change i < j at hij
    change (leadingLowerNat01 ltape i j : F01) = 0
    simp [leadingLowerNat01,not_lt_of_ge (le_of_lt hij),ne_of_lt hij]
  · intro i j hij
    change j < i at hij
    change (leadingUpperNat01 k utape i j : F01) = 0
    simp [leadingUpperNat01,not_lt_of_ge (le_of_lt hij),ne_of_gt hij]
  · intro i
    change (leadingLowerNat01 ltape i i : F01) ≠ 0
    simp [leadingLowerNat01]
  · intro i
    change (leadingUpperNat01 k utape i i : F01) ≠ 0
    rw [leadingUpperNat01, if_neg (lt_irrefl i), if_pos rfl]
    exact pivotDiag01_ne_zero k i

#print axioms leading_injective_of_masked_plu
end
end RectangularH3.External.G29
