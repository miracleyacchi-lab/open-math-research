import CoreFanNestedDerivative590

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module Filter
open scoped Topology
noncomputable section

/-- If the chosen outer columns are independent at the original point,
then matching the true flag dimension makes those same columns a frame
on a common neighbourhood. Every owner's inner frame factors through it. -/
theorem joint_flag_frames_eventual604 {Q I J K : Type}
    [Fintype Q] [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    (F : ℂ → Matrix Q I ℂ) (H : K → ℂ → Matrix Q J ℂ)
    (Z : ℂ → Submodule ℂ (Q → ℂ))
    (L : Matrix I Q ℂ) (hL : L*F 0=1)
    (dF : Matrix Q I ℂ) (hD : ∀ q i, HasDerivAt (fun t => F t q i) (dF q i) 0)
    (hCommon : ∀ᶠ t in 𝓝 (0:ℂ),
      finrank ℂ (Z t)=Fintype.card I ∧
      (∀ i, (F t).col i∈Z t) ∧ ∀ k j, (H k t).col j∈Z t) :
    ∀ᶠ t in 𝓝 (0:ℂ), range (F t).mulVecLin=Z t ∧
      ∀ k, ∃ C : Matrix I J ℂ, H k t=F t*C := by
  classical
  let A (t : ℂ) := L*F t
  have hA (i j) : DifferentiableAt ℂ (fun t => A t i j) 0 :=
    (fan_matrix_entry_deriv355 (fun _ => L) F 0 dF
      (fun i j => hasDerivAt_const (0:ℂ) (L i j)) hD i j).differentiableAt
  have hDet : DifferentiableAt ℂ (fun t => (A t).det) 0 := by
    simp_rw [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    exact DifferentiableAt.fun_finsetProd (fun j _ => hA (σ j) j)
  have hDet₀ : (A 0).det≠0 := by
    change (L*F 0).det≠0
    rw [hL,Matrix.det_one]
    exact one_ne_zero
  filter_upwards [hCommon,hDet.continuousAt.eventually_ne hDet₀] with t ⟨hDim,hF,hH⟩ ht
  have hInv : ((A t)⁻¹*L)*F t=1 := by
    rw [Matrix.mul_assoc,show L*F t=A t from rfl,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)]
  have hInj : Function.Injective (F t).mulVecLin := by
    intro u v huv
    change (F t) *ᵥ u=(F t) *ᵥ v at huv
    have h := congrArg (fun x => ((A t)⁻¹*L) *ᵥ x) huv
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hInv,Matrix.one_mulVec,Matrix.one_mulVec] at h
  have hr : range (F t).mulVecLin≤Z t := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hF i)
  have hEq : range (F t).mulVecLin=Z t := by
    apply Submodule.eq_of_le_of_finrank_le hr
    rw [hDim,LinearMap.finrank_range_of_inj hInj,Module.finrank_fintype_fun_eq_card]
  refine ⟨hEq,fun k => ?_⟩
  have h (j : J) : (H k t).col j∈range (F t).mulVecLin := hEq.symm ▸ hH k j
  choose v hv using h
  refine ⟨Matrix.of fun i j => v j i,?_⟩
  apply Matrix.ext
  intro i j
  exact (congrFun (hv j) i).symm

#print axioms joint_flag_frames_eventual604
end
end RectangularH3.FortyEight.SmallWide
