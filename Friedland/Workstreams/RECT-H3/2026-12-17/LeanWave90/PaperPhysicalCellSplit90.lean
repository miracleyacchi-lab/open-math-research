import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.MvPolynomial.Eval

/-! Reindex a single physical cell, not separate copies of a shared cell.
A split pivot/complement system is exactly the original cell equation. -/
namespace RectangularH3.Paper
open Matrix MvPolynomial
open scoped Matrix
universe u
variable {K I R J P F : Type u} [Field K] [Fintype J] [Fintype P] [Fintype F]

theorem physical_cell_split90 (W : Matrix R J (MvPolynomial I K))
    (e : P ⊕ F ≃ J) (x : I → K) (z : J → K) :
    (W.submatrix id (e ∘ Sum.inl)).map (aeval x) *ᵥ (z ∘ e ∘ Sum.inl) +
    (W.submatrix id (e ∘ Sum.inr)).map (aeval x) *ᵥ (z ∘ e ∘ Sum.inr) =
      W.map (aeval x) *ᵥ z := by
  have hm :
      (W.map (aeval x)).submatrix id e *ᵥ (z ∘ e) =
      (W.submatrix id (e ∘ Sum.inl)).map (aeval x) *ᵥ (z ∘ e ∘ Sum.inl) +
      (W.submatrix id (e ∘ Sum.inr)).map (aeval x) *ᵥ (z ∘ e ∘ Sum.inr) := by
    ext i
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_apply,Matrix.submatrix_apply]
  rw [← hm,Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

#print axioms physical_cell_split90
end RectangularH3.Paper
