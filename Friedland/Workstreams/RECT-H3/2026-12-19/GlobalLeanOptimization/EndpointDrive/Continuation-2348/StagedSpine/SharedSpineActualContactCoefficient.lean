import SharedSpineActualContactKernelGap

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct
variable {C X : Type*} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- On the same physical projected configuration, the genuine all-pure-lifts
contact assertion produces both the exact lost tensor space and the actual
zero-lift kernel. This is the literal coefficient identity for formula (4). -/
theorem actual_contact_coefficient_from_pure_lifts
    {r m L c E p H ν σ : ℕ}
    (z : Fin r → C) (T : Fin r → Submodule ℂ X)
    (T₀ : Dual ℂ (C ⊗[ℂ] X))
    (hT₀ : T₀ ∈ (LinearMap.range (projectedMovingArm z (fun i => (T i).subtype))).dualAnnihilator)
    (hmax : ∀ G ∈ (LinearMap.range (projectedMovingArm z (fun i => (T i).subtype))).dualAnnihilator,
      finrank ℂ (LinearMap.range (TensorProduct.curry G)) ≤
        finrank ℂ (LinearMap.range (TensorProduct.curry T₀)))
    (J : Fin r → Submodule ℂ ((LinearMap.range (TensorProduct.curry T₀)).dualCoannihilator))
    (hJin : ∀ i, (J i).map ((LinearMap.range (TensorProduct.curry T₀)).dualCoannihilator).subtype ≤ T i)
    (hJdim : ∀ i, finrank ℂ (J i) = m)
    (hTdim : ∀ i, finrank ℂ (T i) = L)
    (hc : finrank ℂ C = c) (hE : finrank ℂ X = E)
    (hp : finrank ℂ (LinearMap.range (TensorProduct.curry T₀)) = p) (hEH : E = p+H)
    (hν : ν + finrank ℂ (LinearMap.range (projectedMovingArm z (fun i => (T i).subtype))) = c*E)
    (hσ : r*L=c*E+σ)
    (hContact : ∀ (e : LinearMap.ker (TensorProduct.curry T₀))
        (v : ((LinearMap.range (TensorProduct.curry T₀)).dualCoannihilator)) (u : ∀ i, T i),
      projectedMovingArm z (fun i => (T i).subtype) u = (e : C) ⊗ₜ[ℂ] (v : X) →
      ∀ i, (u i).val ∈ (J i).map ((LinearMap.range (TensorProduct.curry T₀)).dualCoannihilator).subtype) :
    r*m = ν+σ+(c-p)*H+
      finrank ℂ (LinearMap.range (selectedTerm (fun i => (TensorProduct.curry T₀).rangeRestrict (z i)) J)) := by
  let U := TensorProduct.curry T₀
  let P := LinearMap.range U
  let S := P.dualCoannihilator
  have hS (v : S) (F : Dual ℂ X) (hF : F ∈ P) : F v = 0 :=
    (Submodule.mem_dualCoannihilator _).mp v.property F hF
  have hSd := Subspace.finrank_add_finrank_dualCoannihilator_eq P
  change finrank ℂ P + finrank ℂ S = finrank ℂ X at hSd
  change finrank ℂ P = p at hp
  rw [hE,hp,hEH] at hSd
  have hSdim : finrank ℂ S = H := by omega
  have hker := LinearMap.finrank_range_add_finrank_ker U
  rw [show finrank ℂ (LinearMap.range U) = p from hp,hc] at hker
  have hk : finrank ℂ (LinearMap.ker U.rangeRestrict) = c-p := by
    rw [LinearMap.ker_rangeRestrict]
    omega
  have hzero : ∀ u : (∀ i, T i), projectedMovingArm z (fun i => (T i).subtype) u = 0 →
      ∀ i, (u i).val ∈ (J i).map S.subtype := by
    intro u hu
    exact hContact 0 0 u (by simpa using hu)
  have hz := actual_contact_zero_kernel_gap z T S J hJin hTdim hzero hν hσ
  have hl := contain_of_maximal_normal_and_contact z (fun i => (T i).subtype) T₀ hT₀ hmax S hS J hContact
  have hl' : LinearMap.range ((LinearMap.ker U.rangeRestrict).subtype.rTensor S) ≤
      LinearMap.range (selectedTerm z J) := by
    rw [LinearMap.ker_rangeRestrict]
    exact hl
  have ht := literal_contact_dimension_identity z J U.rangeRestrict hJdim hz hl'
  change r*m = (ν+σ) + finrank ℂ (LinearMap.ker U.rangeRestrict) * finrank ℂ S +
    finrank ℂ (LinearMap.range (selectedTerm (fun i => U.rangeRestrict (z i)) J)) at ht
  rw [hk,hSdim] at ht
  exact ht

#print axioms actual_contact_coefficient_from_pure_lifts
end RectangularH3.SharedSpine
