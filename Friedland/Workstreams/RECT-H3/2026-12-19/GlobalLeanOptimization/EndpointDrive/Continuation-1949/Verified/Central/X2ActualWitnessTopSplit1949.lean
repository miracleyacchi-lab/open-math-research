import X2ActualWitnessJointTopR21949
import X2NormalizedQuotient0203
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.X2
open LinearMap Module

/-- Complete the *same* jointly chosen top projection to one native
split. The designated seed also occurs in J. This theorem never
changes any of the literal banks J to make a pivot invertible. -/
theorem actual_witness_top_split1858
    {K T F N I : Type*} [Field K] [Infinite K] [Fintype T] [Fintype F] [Fintype N] [Fintype I]
    (J : T → (F→K) →ₗ[K] (N→K)) (seed : T)
    (hJ : ∀ w,Function.Injective (J w))
    (hDim : finrank K (N→K) = finrank K (F→K) + finrank K (I→K)) :
    ∃ SY : (N→K) ≃ₗ[K] (F→K) × (I→K),
      ∀ w,Function.Bijective (frameTop0203 SY (J w)) := by
  obtain ⟨P,hP⟩ := actual_witness_joint_top1858 J hJ
  have hOnto : Function.Surjective P := by
    intro y
    obtain ⟨a,ha⟩ := (hP seed).2 y
    exact ⟨J seed a,ha⟩
  have hRange : P.range = ⊤ := LinearMap.range_eq_top.mpr hOnto
  let W := P.ker
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl W
  have hKDim : finrank K W = finrank K (I→K) := by
    have h := P.finrank_range_add_finrank_ker
    rw [hRange,finrank_top,hDim] at h
    change finrank K P.ker = finrank K (I→K)
    omega
  let Q := (LinearEquiv.ofFinrankEq W (I→K) hKDim).toLinearMap.comp (W.projectionOnto U hU)
  have hQ : Q.range=⊤ := LinearMap.range_eq_top.mpr (by
    intro y
    let z := (LinearEquiv.ofFinrankEq W (I→K) hKDim).symm y
    refine ⟨z.val,?_⟩
    change (LinearEquiv.ofFinrankEq W (I→K) hKDim) (W.projectionOnto U hU z.val) = y
    rw [Submodule.projectionOnto_apply_left hU z,LinearEquiv.apply_symm_apply])
  have hQK : Q.ker = U := by
    unfold Q
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr
      (LinearEquiv.ofFinrankEq W (I→K) hKDim).injective),Submodule.ker_projectionOnto]
  let SY := LinearMap.equivProdOfSurjectiveOfIsCompl P Q hRange hQ (hQK.symm ▸ hU)
  exact ⟨SY, hP⟩

#print axioms actual_witness_top_split1858
end RectangularH3.X2
