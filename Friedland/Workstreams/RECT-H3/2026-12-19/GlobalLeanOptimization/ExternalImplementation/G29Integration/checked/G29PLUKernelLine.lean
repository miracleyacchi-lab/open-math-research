import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3
open Matrix

theorem g29_plu_mulVec_injective {K I : Type*} [Field K] [Fintype I]
    [LinearOrder I] (e : Equiv.Perm I) (A L U : Matrix I I K)
    (hA : A.submatrix e id = L*U)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hLd : ∀ i, L i i ≠ 0) (hUd : ∀ i, U i i ≠ 0) :
    Function.Injective A.mulVec := by
  have hLdet : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hLd i)
  have hUdet : U.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hUd i)
  intro x y hxy
  have ht : (A.submatrix e id) *ᵥ x = (A.submatrix e id) *ᵥ y :=
    congrArg (fun z => z ∘ e) hxy
  rw [hA,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at ht
  exact Matrix.mulVec_injective_of_det_ne_zero hUdet
    (Matrix.mulVec_injective_of_det_ne_zero hLdet ht)

theorem g29_finSucc_kernel_line_of_leading_injective {K J : Type*} [Field K]
    {n : ℕ} (B : Matrix J (Fin (n+1)) K)
    (hP : Function.Injective (B.submatrix id Fin.castSucc).mulVec)
    (q : Fin (n+1) → K) (hq : B *ᵥ q = 0) (hqlast : q (Fin.last n) = 1)
    (u : Fin (n+1) → K) (hu : B *ᵥ u = 0) :
    u = u (Fin.last n) • q := by
  let w := u - u (Fin.last n) • q
  have hl : w (Fin.last n) = 0 := by simp [w,hqlast]
  have hB : B *ᵥ w = 0 := by
    rw [show w=u-u (Fin.last n) • q from rfl,Matrix.mulVec_sub,Matrix.mulVec_smul,hu,hq]
    simp
  have hP0 : (B.submatrix id Fin.castSucc) *ᵥ (w ∘ Fin.castSucc)=0 := by
    funext i
    have h := congrFun hB i
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,hl,mul_zero,add_zero,
      Matrix.submatrix_apply,Function.comp_apply,id_eq] using h
  have hw : w ∘ Fin.castSucc=0 := hP (hP0.trans (Matrix.mulVec_zero _).symm)
  have hz : w=0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun hw j
  exact sub_eq_zero.mp hz

#print axioms g29_plu_mulVec_injective
#print axioms g29_finSucc_kernel_line_of_leading_injective
end RectangularH3
