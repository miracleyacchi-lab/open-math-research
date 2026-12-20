import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace RectangularH3.External.Upper47

open Matrix
noncomputable section

variable {A : Type*} [CommRing A]
variable {P F : Type*} [Fintype P] [DecidableEq P] [Fintype F] [DecidableEq F]

/-- Pivot rows of the denominator-cleared free columns. This definition works
over the integer polynomial ring, not just at the finite-field witness. -/
def clearedPivot (B : Matrix P P A) (N : Matrix P F A) : Matrix P F A :=
  -(B.adjugate * N)

def clearedFree (B : Matrix P P A) : Matrix F F A :=
  B.det • (1 : Matrix F F A)

theorem cleared_columns_annihilated (B : Matrix P P A) (N : Matrix P F A) :
    B * clearedPivot B N + N * clearedFree (F := F) B = 0 := by
  rw [clearedPivot, clearedFree, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, neg_add_cancel]

variable {K : Type*} [CommRing K]

omit [Fintype F] [DecidableEq F] in
theorem cleared_pivot_eval (f : A →+* K) (B : Matrix P P A) (N : Matrix P F A) :
    (clearedPivot B N).map f = clearedPivot (f.mapMatrix B) (N.map f) := by
  have hn (M : Matrix P F A) : (-M).map f = -(M.map f) := by
    ext i j
    exact map_neg f (M i j)
  rw [clearedPivot, clearedPivot, hn, Matrix.map_mul]
  exact congrArg (fun T : Matrix P P K => -(T * N.map f)) (f.map_adjugate B)

end

end RectangularH3.External.Upper47

#print axioms RectangularH3.External.Upper47.cleared_columns_annihilated
#print axioms RectangularH3.External.Upper47.cleared_pivot_eval
