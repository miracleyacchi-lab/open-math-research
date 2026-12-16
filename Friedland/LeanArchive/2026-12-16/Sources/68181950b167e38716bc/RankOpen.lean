import ContactColumns
import Mathlib.LinearAlgebra.Matrix.Rank

/-! At least the rank of one actual specialization persists on a
principal open. Used to certify kernel-dimension upper bounds without
choosing bases in the moving kernels. -/
namespace RectangularH3.Gale
open MvPolynomial
noncomputable section

variable {σ I J : Type*} [Fintype I] [Fintype J]

theorem generic_rank_ge (M : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ) :
    Contact.Generic (fun x : σ → ℂ => (M.map (eval z)).rank ≤ (M.map (eval x)).rank) := by
  classical
  let A := M.map (eval z)
  let S := LinearMap.range A.mulVecLin
  let e : S ≃ₗ[ℂ] (Fin A.rank → ℂ) := (Module.finBasis ℂ S).equivFun
  obtain ⟨q,hq⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P := LinearMap.toMatrix' (e.toLinearMap.comp q)
  have hP : P.mulVecLin = e.toLinearMap.comp q := LinearMap.toMatrix'_toLin' _
  have hw : Function.Surjective (P*A).mulVec := by
    intro t
    let a : S := e.symm t
    obtain ⟨u,hu⟩ : ∃ u, A.mulVecLin u = a.val := a.property
    refine ⟨u,?_⟩
    rw [← Matrix.mulVec_mulVec]
    change P.mulVecLin (A.mulVecLin u) = t
    rw [hP,hu,LinearMap.comp_apply]
    have hleft : q a.val=a := congrFun (congrArg DFunLike.coe hq) a
    rw [hleft]
    exact e.apply_symm_apply _
  let N := P.map (C : ℂ →+* MvPolynomial σ ℂ) * M
  have hN (x : σ → ℂ) : N.map (eval x) = P * M.map (eval x) := by
    have hconst : (P.map (C : ℂ →+* MvPolynomial σ ℂ)).map (eval x) = P := by
      ext i j
      simp [Matrix.map_apply]
    rw [N,Matrix.map_mul,hconst]
  have hs : Contact.Generic (fun x : σ → ℂ => Function.Surjective (N.map (eval x)).mulVec) := by
    exact Contact.generic_surjective N ⟨z,by rw [hN]; exact hw⟩
  apply hs.mono
  intro x hx
  rw [hN] at hx
  have hRank : (P*M.map (eval x)).rank = A.rank := by
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.mpr hx,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    rfl
  exact hRank ▸ Matrix.rank_mul_le_right P (M.map (eval x))

#print axioms generic_rank_ge
end
end RectangularH3.Gale
