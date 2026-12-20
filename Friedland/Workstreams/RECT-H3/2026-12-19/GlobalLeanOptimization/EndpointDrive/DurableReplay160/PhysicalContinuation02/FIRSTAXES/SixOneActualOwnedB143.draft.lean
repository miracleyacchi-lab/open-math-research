import SixOneGenuineArms142
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.FirstAxes.SixOne
open Matrix Polynomial
noncomputable section
variable {A B C L : Type*} [Fintype L] [Fintype B] [DecidableEq B]

def actualOwnedBColumns143 (base v : L → A → ℂ) (z : L → C → ℂ) :
    Matrix (A×B×C) (L×B) ℂ[X] :=
  Matrix.of fun p j => (Polynomial.C (base j.1 p.1)+X*Polynomial.C (v j.1 p.1)) *
    Polynomial.C ((Pi.single j.2 (1:ℂ) : B → ℂ) p.2.1) * Polynomial.C (z j.1 p.2.2)

omit [Fintype L] [Fintype B] in
theorem actualOwnedBColumns_tangent143 (base v : L → A → ℂ) (y : L → B → ℂ)
    (z : L → C → ℂ) (δ : ℂ) (j : L×B) :
    ((actualOwnedBColumns143 base v z).map (evalRingHom δ)).col j ∈
      trueTangentSpan (fun i => radialFactor (base i) (v i) δ) y z := by
  apply Submodule.subset_span
  right
  left
  refine ⟨j.1,Pi.single j.2 1,?_⟩
  funext p
  simp only [actualOwnedBColumns143, Matrix.col_apply, Matrix.map_apply, Matrix.of_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, simpleTensor, radialFactor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem actualOwnedBColumns_recover143 (base v : L → A → ℂ) (z : L → C → ℂ)
    (Y : L → B → ℂ) :
    ((actualOwnedBColumns143 base v z).map (evalRingHom 0)).mulVec (fun j => Y j.1 j.2) =
      fun p => ∑ i, base i p.1 * Y i p.2.1 * z i p.2.2 := by
  classical
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, actualOwnedBColumns143,
    Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single p.2.1]
  · simp only [Pi.single_eq_same, mul_one]
    ring
  · intro b _ hb
    simp [Pi.single_eq_of_ne (Ne.symm hb)]
  · simp

#print axioms actualOwnedBColumns_tangent143
#print axioms actualOwnedBColumns_recover143
end
end RectangularH3.FirstAxes.SixOne
