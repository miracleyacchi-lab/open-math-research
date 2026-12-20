import SharedSpineFullMultibatchScalarNormalRange
import SharedSpineRawPairNormalQuotient

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct

/-- The exact Q-reference equation: the specified dual frame in the
physical scalar quotient pulls back to the original marked-pair normal.
A single fixed coordinate map reads every such column back identically. -/
theorem scalar_physical_Q_reference_raw_frame
    {K V W I H q : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype H] [DecidableEq H] [Fintype q]
    (Φ : V →ₗ[K] W) (hΦ : Function.Surjective Φ)
    (R : Submodule K V) (hR : R = LinearMap.ker Φ)
    (T : I → Submodule K V)
    (J : I → (q → K) →ₗ[K] Dual K W)
    (hJ : ∀ i, LinearMap.range (J i) = ((T i).map Φ).dualAnnihilator)
    (b : Dual K W ≃ₗ[K] (H → K)) :
    ∃ C : Dual K V →ₗ[K] (H → K),
      Function.Bijective (C.domRestrict R.dualAnnihilator) ∧
      (∀ i, LinearMap.range (Φ.dualMap.comp (J i)) = (R ⊔ T i).dualAnnihilator) ∧
      ∀ i (u : q → K), C (Φ.dualMap (J i u)) = b (J i u) := by
  classical
  have hMap : LinearMap.range Φ.dualMap = R.dualAnnihilator := by
    rw [hR, LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  have hInj : Function.Injective Φ.dualMap := LinearMap.dualMap_injective_of_surjective hΦ
  obtain ⟨L,hL⟩ := Φ.dualMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hInj)
  let C := b.toLinearMap.comp L
  have hC (f : Dual K W) : C (Φ.dualMap f) = b f := by
    change b (L (Φ.dualMap f)) = b f
    have hf : L (Φ.dualMap f) = f := LinearMap.congr_fun hL f
    rw [hf]
  refine ⟨C,⟨?_,?_⟩,?_,fun i u => hC (J i u)⟩
  · intro u v huv
    have hu : u.val ∈ LinearMap.range Φ.dualMap := by rw [hMap]; exact u.property
    have hv : v.val ∈ LinearMap.range Φ.dualMap := by rw [hMap]; exact v.property
    obtain ⟨u',hu'⟩ := hu
    obtain ⟨v',hv'⟩ := hv
    have hEq : b u' = b v' := by
      rw [← hC u', ← hC v', hu',hv']
      exact huv
    exact Subtype.ext (hu'.symm.trans ((congrArg Φ.dualMap (b.injective hEq)).trans hv'))
  · intro t
    refine ⟨⟨Φ.dualMap (b.symm t),?_⟩,?_⟩
    · rw [← hMap]
      exact ⟨_,rfl⟩
    · change C (Φ.dualMap (b.symm t)) = t
      rw [hC,b.apply_symm_apply]
  · intro i
    ext f
    constructor
    · rintro ⟨u,rfl⟩
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      obtain ⟨r,hr,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
      change (J i u) (Φ (r+t)) = 0
      have h0 : Φ r = 0 := LinearMap.mem_ker.mp (hR ▸ hr)
      have ht' : Φ t ∈ (T i).map Φ := Submodule.mem_map_of_mem ht
      have hJ' : J i u ∈ ((T i).map Φ).dualAnnihilator := by
        rw [← hJ i]
        exact ⟨u,rfl⟩
      rw [map_add,h0,zero_add]
      exact (Submodule.mem_dualAnnihilator _).mp hJ' _ ht'
    · intro hf
      have hfr : f ∈ R.dualAnnihilator := by
        apply (Submodule.mem_dualAnnihilator _).mpr
        intro v hv
        exact (Submodule.mem_dualAnnihilator _).mp hf _ ((show R ≤ R ⊔ T i from le_sup_left) hv)
      have hf' : f ∈ LinearMap.range Φ.dualMap := by rwa [hMap]
      obtain ⟨ψ,hψ⟩ := hf'
      have hψ' : ψ ∈ ((T i).map Φ).dualAnnihilator := by
        apply (Submodule.mem_dualAnnihilator _).mpr
        rintro _ ⟨v,hv,rfl⟩
        have h := (Submodule.mem_dualAnnihilator _).mp hf v ((show T i ≤ R ⊔ T i from le_sup_right) hv)
        rw [← hψ] at h
        exact h
      have hψ'' : ψ ∈ LinearMap.range (J i) := by rwa [hJ i]
      obtain ⟨u,hu⟩ := hψ''
      refine ⟨u,?_⟩
      change Φ.dualMap (J i u) = f
      rw [hu,hψ]

#print axioms scalar_physical_Q_reference_raw_frame
end RectangularH3.SharedSpine
