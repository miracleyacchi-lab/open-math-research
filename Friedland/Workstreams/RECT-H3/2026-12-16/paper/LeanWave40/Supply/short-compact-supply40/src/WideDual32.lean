import SplitRaw26
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Coordinate duality for genuine B and C arms.
The underlying map is the actual augmented tangent matrix. -/
namespace RectangularH3.Wide29.Chain
open Split26
open scoped BigOperators

variable {I J K B C : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype B] [Fintype C]

theorem zero_dual {M N : Type} [Fintype M] [Fintype N]
    (A : Matrix M N ℂ) (h : ∀ T, A.vecMul T = 0 → T = 0) :
    Function.Surjective A.mulVec := by
  have hinj : Function.Injective A.vecMul := by
    intro T U hu
    apply sub_eq_zero.mp
    apply h
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hu
  change Function.Surjective A.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact (Matrix.vecMul_injective_iff.mp hinj).rank_matrix

variable (xb : B → I → ℂ) (zb : B → K → ℂ) (xc : C → I → ℂ) (yc : C → J → ℂ)
def purePar : Par I J K (Fin 0) (Fin 0) B C → ℂ
  | .inl (.inr (.inl t),i) => xb t i
  | .inl (.inr (.inr t),i) => xc t i
  | .inr (.inl (.inr (.inr t),j)) => yc t j
  | .inr (.inr (.inr (.inr t),k)) => zb t k
  | _ => 0

theorem pure_from_dual
    (ht : ∀ T : Row I J K → ℂ,
      (∀ t j, ∑ k, (∑ i, T (i,j,k)*xb t i)*zb t k=0) →
      (∀ t k, ∑ j, (∑ i, T (i,j,k)*xc t i)*yc t j=0) → T = 0) :
    Realized I J K (Fin 0) (Fin 0) B C := by
  refine ⟨purePar xb zb xc yc, zero_dual _ ?_⟩
  intro T h
  apply ht T
  · intro t j
    have H := congrFun h (.inr (.inr (.inl (t,j))))
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, matrix,
      x,z,purePar, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,Pi.zero_apply] at H
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact H
  · intro t k
    have H := congrFun h (.inr (.inr (.inr (t,k))))
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, matrix,
      x,y,purePar, mul_ite, mul_zero, Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Pi.zero_apply] at H
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact H

#print axioms zero_dual
#print axioms pure_from_dual
end RectangularH3.Wide29.Chain
