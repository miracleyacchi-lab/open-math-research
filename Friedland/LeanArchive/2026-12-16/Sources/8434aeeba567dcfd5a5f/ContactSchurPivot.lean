import ContactPivotPolynomial
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.Contact
open Polynomial
variable {K H I J : Type*} [Field K] [Fintype H] [Fintype J] [DecidableEq H]

/-- Concrete denominator-cleared Schur identity, over the coefficient
ring of a polynomial family. -/
theorem schur_pivot_factorization (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (D : Matrix I J K[X]) (E : Matrix H H K[X])
    (d : K[X]) (hA : A * E = d • 1) (hD : C * (E * B) = d • D) :
    d • Matrix.fromBlocks A B C D =
      Matrix.fromRows A C * Matrix.fromCols (d • 1) (E * B) := by
  rw [Matrix.fromRows_mul_fromCols,← Matrix.mul_assoc A E B,hA,hD]
  simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_fromBlocks]

/-- Schur pivot over a nonvanishing scalar gives the first-order
kernel lift directly for the actual four-block matrix. -/
theorem schur_pivot_kernel_lift (t : K) (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (D : Matrix I J K[X]) (E : Matrix H H K[X])
    (d : K[X]) (hd : d.eval t ≠ 0)
    (hA : A * E = d • 1) (hA' : E * A = d • 1) (hD : C * (E * B) = d • D)
    (x : H ⊕ J → K) (hx : (evalMatrix t (Matrix.fromBlocks A B C D)).mulVec x = 0) :
    ∃ y : H ⊕ J → K, (jetMatrix t (Matrix.fromBlocks A B C D)).mulVec x =
      (evalMatrix t (Matrix.fromBlocks A B C D)).mulVec y := by
  have hv : evalMatrix t (1 : Matrix H H K[X]) = 1 := by
    ext i j
    simp [Matrix.map_apply,Matrix.one_apply,apply_ite]
  have hEA := congrArg (evalMatrix t) hA'
  rw [evalMatrix_mul,evalMatrix_smul,hv] at hEA
  have hₗ : Function.Injective (evalMatrix t (Matrix.fromRows A C)).mulVec := by
    intro v w he
    have he' : (evalMatrix t A).mulVec v = (evalMatrix t A).mulVec w := by
      funext i
      exact congrFun he (.inl i)
    have ht := congrArg (evalMatrix t E).mulVec he'
    rw [Matrix.mulVec_mulVec,hEA,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_mulVec,hEA,Matrix.smul_mulVec,Matrix.one_mulVec] at ht
    exact smul_right_injective _ hd ht
  have hᵣ : Function.Surjective (evalMatrix t (Matrix.fromCols (d • 1) (E * B))).mulVec := by
    intro v
    refine ⟨Sum.elim (fun i => v i / d.eval t) (fun _ => 0),?_⟩
    have hEq : evalMatrix t (Matrix.fromCols (d • 1) (E * B)) =
      Matrix.fromCols (d.eval t • (1 : Matrix H H K)) (evalMatrix t (E * B)) := by
      ext i (j|j)
      · simp [Matrix.map_apply,Matrix.one_apply,mul_ite]
      · rfl
    rw [hEq,Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_zero,add_zero,
      Matrix.smul_mulVec,Matrix.one_mulVec]
    funext i
    change d.eval t * (v i / d.eval t) = v i
    rw [mul_comm,div_mul_cancel₀ _ hd]
  exact polynomial_chart_kernel_lift t _ d _ _ hd
    (schur_pivot_factorization A B C D E d hA hD) hₗ hᵣ x hx

#print axioms schur_pivot_kernel_lift
end RectangularH3.Contact
