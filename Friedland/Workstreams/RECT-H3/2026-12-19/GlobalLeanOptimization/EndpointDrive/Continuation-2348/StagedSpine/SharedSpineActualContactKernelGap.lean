import SharedSpineContactActualContain
import SharedSpineContactIdentity

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct
variable {C X : Type*} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup X] [Module ℂ X]

/-- The literal reduced tangent uses the true projected pair subspaces.
Every contact J is included into its original label's projected tangent. -/
noncomputable def contactToProjectedTangents {r : ℕ}
    (T : Fin r → Submodule ℂ X) (S : Submodule ℂ X) (J : Fin r → Submodule ℂ S)
    (hJ : ∀ i, (J i).map S.subtype ≤ T i) :
    (∀ i, J i) →ₗ[ℂ] ∀ i, T i :=
  LinearMap.pi fun i =>
    (((S.subtype.comp (J i).subtype).codRestrict (T i) (fun v =>
      hJ i ⟨v,v.property,rfl⟩)).comp (LinearMap.proj i))

theorem contactToProjectedTangents_apply {r : ℕ}
    (T : Fin r → Submodule ℂ X) (S : Submodule ℂ X) (J : Fin r → Submodule ℂ S)
    (hJ : ∀ i, (J i).map S.subtype ≤ T i) (u : ∀ i, J i) (i : Fin r) :
    ((contactToProjectedTangents T S J hJ u) i).val = (((u i).val : S) : X) := rfl

/-- Genuine zero-lift readback identifies the two kernels at the same mark,
not just their dimensions. In the original contact argument, hZero is the
e=0, v=0 instance of the statement for every pure lift. -/
theorem contact_kernel_equiv_actual_projected {r : ℕ}
    (z : Fin r → C) (T : Fin r → Submodule ℂ X) (S : Submodule ℂ X) (J : Fin r → Submodule ℂ S)
    (hJ : ∀ i, (J i).map S.subtype ≤ T i)
    (hZero : ∀ u : (∀ i, T i), projectedMovingArm z (fun i => (T i).subtype) u = 0 →
      ∀ i, (u i).val ∈ (J i).map S.subtype) :
    Nonempty (LinearMap.ker (selectedTerm z J) ≃ₗ[ℂ]
      LinearMap.ker (projectedMovingArm z (fun i => (T i).subtype))) := by
  classical
  let A := projectedMovingArm z (fun i => (T i).subtype)
  let B := selectedTerm z J
  let E := contactToProjectedTangents T S J hJ
  let ι := S.subtype.lTensor C
  have hι : Function.Injective ι := by
    obtain ⟨q,hq⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    have h : (q.lTensor C).comp ι = LinearMap.id := by
      change (q.lTensor C).comp (S.subtype.lTensor C) = LinearMap.id
      rw [← LinearMap.lTensor_comp, hq, LinearMap.lTensor_id]
    intro u v huv
    have H := congrArg (q.lTensor C) huv
    exact (LinearMap.congr_fun h u).symm.trans (H.trans (LinearMap.congr_fun h v))
  have hE : Function.Injective E := by
    intro u v h
    funext i
    apply Subtype.ext
    apply S.injective_subtype
    exact congrArg (fun w : (∀ i, T i) => (w i).val) h
  have hcomp (u : ∀ i, J i) : A (E u) = ι (B u) := by
    rw [show A (E u) = ∑ i, z i ⊗ₜ[ℂ] (E u i).val from projectedMovingArm_apply ..]
    rw [show B u = ∑ i, z i ⊗ₜ[ℂ] ((u i).val : S) from selectedTerm_apply .., map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [contactToProjectedTangents_apply,LinearMap.lTensor_tmul]
    rfl
  let f : LinearMap.ker B →ₗ[ℂ] LinearMap.ker A :=
    (E.comp (LinearMap.ker B).subtype).codRestrict (LinearMap.ker A) (fun u => by
      change A (E u.val) = 0
      rw [hcomp, show B u.val = 0 from u.property,map_zero])
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro u v huv
    exact Subtype.ext (hE (congrArg Subtype.val huv))
  · intro v
    have h := hZero v.val v.property
    choose w hw hw' using h
    let u : ∀ i, J i := fun i => ⟨w i,hw i⟩
    have huV : E u = v.val := by
      funext i
      apply Subtype.ext
      exact hw' i
    have hu : B u = 0 := by
      apply hι
      rw [← hcomp,huV,show A v.val = 0 from v.property,map_zero]
    exact ⟨⟨u,hu⟩, Subtype.ext huV⟩

/-- The same actual projected contact kernel has dimension ν+σ, using
rank-nullity of the actual reduced derivative and genuine zero-lift readback. -/
theorem actual_contact_zero_kernel_gap
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ C]
    {r L E c ν σ : ℕ}
    (z : Fin r → C) (T : Fin r → Submodule ℂ X) (S : Submodule ℂ X) (J : Fin r → Submodule ℂ S)
    (hJ : ∀ i, (J i).map S.subtype ≤ T i)
    (hT : ∀ i, finrank ℂ (T i) = L)
    (hZero : ∀ u : (∀ i, T i), projectedMovingArm z (fun i => (T i).subtype) u = 0 →
      ∀ i, (u i).val ∈ (J i).map S.subtype)
    (hν : ν + finrank ℂ (LinearMap.range (projectedMovingArm z (fun i => (T i).subtype))) = c*E)
    (hσ : r*L=c*E+σ) :
    finrank ℂ (LinearMap.ker (selectedTerm z J)) = ν+σ := by
  obtain ⟨e⟩ := contact_kernel_equiv_actual_projected z T S J hJ hZero
  rw [e.finrank_eq]
  have hh := LinearMap.finrank_range_add_finrank_ker (projectedMovingArm z (fun i => (T i).subtype))
  simp only [Module.finrank_pi_fintype,hT,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change _ + _ = r*L at hh
  omega

#print axioms actual_contact_zero_kernel_gap
end RectangularH3.SharedSpine
