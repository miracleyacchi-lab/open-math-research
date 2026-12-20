import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Defs

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix Module LinearMap
open scoped BigOperators

/-- Literal row chart cotangent, in the same physical coordinates
used by F and dot F. -/
def traceDualMatrix {b h : ℕ} (ℓ : Dual ℂ (Matrix (Fin h) (Fin b) ℂ)) :
    Matrix (Fin b) (Fin h) ℂ := fun j i => ℓ (Matrix.single i j 1)

theorem traceDualMatrix_apply {b h : ℕ}
    (ℓ : Dual ℂ (Matrix (Fin h) (Fin b) ℂ)) (D : Matrix (Fin h) (Fin b) ℂ) :
    ℓ D = Matrix.trace (traceDualMatrix ℓ*D) := by
  rw [Matrix.trace_mul_comm]
  calc
    _ = ∑ i, ∑ j, ℓ (Matrix.single i j (D i j)) := by
      nth_rw 1 [Matrix.matrix_eq_sum_single D]
      simp only [map_sum]
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,traceDualMatrix]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← show D i j • Matrix.single i j (1:ℂ) = Matrix.single i j (D i j) from by
        rw [Matrix.smul_single,smul_eq_mul,mul_one],map_smul,smul_eq_mul]

/-- The cotangent to the physical row image, after identifying row maps
along changes of basis of Y (D→D+F S), is exactly a trace covector T
with T F=0. This is the finite-dimensional row-chart algebra in POLES §1. -/
theorem traceDualMatrix_kills_row_frame_iff {b h : ℕ}
    (ℓ : Dual ℂ (Matrix (Fin h) (Fin b) ℂ)) (F : Matrix (Fin h) (Fin b) ℂ) :
    (∀ S : Matrix (Fin b) (Fin b) ℂ, ℓ (F*S) = 0) ↔ traceDualMatrix ℓ * F = 0 := by
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.2
    intro S
    rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.mul_assoc, ← traceDualMatrix_apply]
    exact h S
  · intro h S
    rw [traceDualMatrix_apply, ← Matrix.mul_assoc, h, Matrix.zero_mul, Matrix.trace_zero]

#print axioms traceDualMatrix_apply
#print axioms traceDualMatrix_kills_row_frame_iff
end RectangularH3.FiveCorePoles.Cotangent
