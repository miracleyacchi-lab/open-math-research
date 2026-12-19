import CoreFanCoefficientPhysicalWidth509

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

theorem contact_quotient_dim513 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (R S : Submodule ℂ V) (h : R≤S) :
    finrank ℂ (S.map R.mkQ)+finrank ℂ R=finrank ℂ S := by
  let q := R.mkQ.domRestrict S
  have hR : range q=S.map R.mkQ := by
    change range (R.mkQ.comp S.subtype)=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : ker q=R.comap S.subtype := by rw [LinearMap.ker_domRestrict,Submodule.ker_mkQ]
  have hQ := q.finrank_range_add_finrank_ker
  rw [hR,hk,(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at hQ
  exact hQ

theorem contact_dual_comap_dim513 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : V ≃ₗ[ℂ] Module.Dual ℂ V) (S : Submodule ℂ (Module.Dual ℂ V)) :
    finrank ℂ (S.comap D.toLinearMap)=finrank ℂ S := by
  let A := S.comap D.toLinearMap
  have hei : A.map D.toLinearMap=S := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hz
      have he := D.apply_symm_apply z
      refine ⟨D.symm z,?_,he⟩
      change D (D.symm z)∈S
      rwa [he]
  exact (Submodule.equivMapOfInjective D.toLinearMap D.injective A).finrank_eq.trans
    (congrArg (fun W : Submodule ℂ (Module.Dual ℂ V) => finrank ℂ W) hei)

theorem actual_scalar_flag_dims513 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ)
    (hInd : LinearIndependent ℂ (literalRadial302 (x ∘ inc))) :
    let R := rawRadialSpan313 (x ∘ inc)
    let S := extendedContact308 inc f x
    finrank ℂ (actualCoefficient460 inc f x ∅)+finrank ℂ (S.map R.mkQ)=a*b-r := by
  let R := rawRadialSpan313 (x ∘ inc)
  let S := extendedContact308 inc f x
  let D := dotProductEquiv ℂ (Fin a × Fin b)
  have h0 : actualCoefficient460 inc f x ∅ = S.dualAnnihilator.comap D.toLinearMap := by
    ext v
    simp only [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
    exact ⟨And.left,fun h => ⟨h,fun j => (Finset.notMem_empty _ j.property).elim⟩⟩
  have hRad : finrank ℂ R=r := by
    unfold R rawRadialSpan313
    rw [finrank_span_eq_card hInd,Fintype.card_fin]
  have h₁ := contact_quotient_dim513 R S (fan_actual_contact_contains_radial320 inc f x)
  rw [hRad] at h₁
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h₂
  change finrank ℂ (actualCoefficient460 inc f x ∅)+finrank ℂ (S.map R.mkQ)=a*b-r
  rw [h0,contact_dual_comap_dim513]
  omega

#print axioms actual_scalar_flag_dims513
end
end RectangularH3.FortyEight.SmallWide
