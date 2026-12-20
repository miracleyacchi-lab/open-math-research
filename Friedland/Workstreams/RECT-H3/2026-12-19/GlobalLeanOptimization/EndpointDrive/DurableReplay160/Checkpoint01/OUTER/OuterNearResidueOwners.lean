import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace RectangularH3.PaperOuter44.Receiver
open Matrix
noncomputable section

variable {I W J : Type} [Fintype I] [DecidableEq I]
  [Fintype W] [DecidableEq W] [Fintype J]

/-- In the actual selected residue rows, dependence of the source charges
gives a left relation supported on the private rows of one evaluation. -/
theorem near_residue_owner_independent
    (A : Matrix (I ⊕ (W × I)) (I ⊕ (W × I)) ℂ)
    (w : W → J → ℂ) (F : I → (I ⊕ (W × I)) → J → ℂ)
    (i₀ : I) (hdet : A.det ≠ 0)
    (hrows : ∀ u i c, A (.inr (u,i)) c = ∑ j,w u j*F i c j) :
    LinearIndependent ℂ w := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha u
  let b : I ⊕ (W × I) → ℂ :=
    Sum.elim (fun _ => 0) (fun p => if p.2=i₀ then a p.1 else 0)
  have hb : Matrix.vecMul b A = 0 := by
    funext c
    rw [Matrix.vecMul_apply,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]
    change (∑ i : I, (0:ℂ) * A (.inl i) c) +
      (∑ i : W, ∑ j : I, (if j=i₀ then a i else 0)*A (.inr (i,j)) c)=0
    simp only [zero_mul,Finset.sum_const_zero,zero_add,ite_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    simp_rw [hrows,Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    have hh (j : J) : ∑ i : W, a i*w i j = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
        using congrFun ha j
    simp only [hh,zero_mul,Finset.sum_const_zero]
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hz : b = 0 := hinj (by simpa only [Matrix.zero_vecMul] using hb)
  simpa [b] using congrFun hz (.inr (u,i₀))

#print axioms near_residue_owner_independent
end
end RectangularH3.PaperOuter44.Receiver
