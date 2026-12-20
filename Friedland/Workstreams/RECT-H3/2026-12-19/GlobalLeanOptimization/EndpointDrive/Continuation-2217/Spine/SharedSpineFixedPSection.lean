import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Abel

namespace RectangularH3.SharedSpine
open Matrix
variable {K I V D : Type*} [CommRing K]
    [Fintype I] [Fintype V] [Fintype D] [DecidableEq I]

/-- Numerator of the centered fixed-P prescription in SHARED_SPINE §1.
E inserts the pivot columns. All rows, including the fixed P, stay in
one physical V-coordinate system. -/
def fixedPSectionNumerator (Z : Matrix I V K) (Θ : Matrix I D K)
    (P : Matrix D V K) (L : Matrix I I K) (B : Matrix V V K) (E : Matrix V I K) :
    Matrix V V K :=
  (Z * E).det • B + E * ((Z * E).adjugate * (L * Z - Θ * P - Z * B))

theorem fixedP_prescription_on_original_rows
    (Z : Matrix I V K) (Θ : Matrix I D K) (P : Matrix D V K)
    (L : Matrix I I K) (B : Matrix V V K) (E : Matrix V I K) :
    Z * fixedPSectionNumerator Z Θ P L B E + (Z * E).det • (Θ * P) =
      (Z * E).det • (L * Z) := by
  rw [fixedPSectionNumerator, Matrix.mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc Z E, ← Matrix.mul_assoc (Z * E) (Z * E).adjugate,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_sub]
  abel

/-- At a reference with the actual prescribed annihilator, the
correction vanishes. Thus its own nonzero guards survive the section. -/
theorem fixedP_prescription_at_actual_reference
    (Z : Matrix I V K) (Θ : Matrix I D K) (P : Matrix D V K)
    (L : Matrix I I K) (B : Matrix V V K) (E : Matrix V I K)
    (h : Z * B + Θ * P = L * Z) :
    fixedPSectionNumerator Z Θ P L B E = (Z * E).det • B := by
  rw [fixedPSectionNumerator, ← h]
  have hzero : Z * B + Θ * P - Θ * P - Z * B = 0 := by abel
  rw [hzero, Matrix.mul_zero, Matrix.mul_zero, add_zero]

#print axioms fixedP_prescription_on_original_rows
#print axioms fixedP_prescription_at_actual_reference
end RectangularH3.SharedSpine
