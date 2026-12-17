import ContactColumns
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! At least the rank of one actual specialization persists on a
principal open. Used to certify kernel-dimension upper bounds without
choosing bases in the moving kernels. -/
namespace RectangularH3.Gale
open MvPolynomial
noncomputable section

variable {σ I J : Type*} [Fintype I] [Fintype J]

abbrev rankC (M : Matrix I J ℂ) : ℕ := Module.finrank ℂ (LinearMap.range M.mulVecLin)

theorem generic_rank_ge (M : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ) :
    Contact.Generic (fun x : σ → ℂ => rankC (M.map (eval z)) ≤ rankC (M.map (eval x))) := by
  classical
  let A := M.map (eval z)
  let S := LinearMap.range A.mulVecLin
  let e : S ≃ₗ[ℂ] (Fin (rankC A) → ℂ) := (Module.finBasis ℂ S).equivFun
  obtain ⟨q,hq⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P := LinearMap.toMatrix' (e.toLinearMap.comp q)
  have hP : P.mulVecLin = e.toLinearMap.comp q := Matrix.toLin'_toMatrix' _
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
    change ((P.map (C : ℂ →+* MvPolynomial σ ℂ)) * M).map (eval x) = P * M.map (eval x)
    rw [Matrix.map_mul,hconst]
  have hs : Contact.Generic (fun x : σ → ℂ => Function.Surjective (N.map (eval x)).mulVec) := by
    exact Contact.generic_surjective N ⟨z,by rw [hN]; exact hw⟩
  apply hs.mono
  intro x hx
  rw [hN] at hx
  let B := M.map (eval x)
  let T := LinearMap.range B.mulVecLin
  let qx := P.mulVecLin.comp T.subtype
  have hqx : Function.Surjective qx := by
    intro b
    obtain ⟨w,hw⟩ := hx b
    refine ⟨⟨B.mulVecLin w,⟨w,rfl⟩⟩,?_⟩
    rw [← Matrix.mulVec_mulVec] at hw
    exact hw
  have hh := LinearMap.finrank_le_finrank_of_surjective hqx
  rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh

#print axioms generic_rank_ge
end
end RectangularH3.Gale
