import SharedSpineFixedPPhysicalReference


namespace RectangularH3.SharedSpine
open Module LinearMap

/-- The change fixing an already chosen projection transports simultaneously both
ranks and joint directness of the entire literal pencil annihilators. -/
theorem fixedP_reference_transport_entire_family
    {K V D I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [Fintype I]
    (P₀ P : V →ₗ[K] D) (h₀ : Function.Surjective P₀) (hP : Function.Surjective P)
    (A₀ : V →ₗ[K] V) (lam : I → K)
    (hRank₀ : ∀ i, Function.Injective (fun v => (A₀ v - lam i • v,P₀ v)))
    (hDirect₀ : ∀ (z : I → Dual K V) (t : I → Dual K D),
      (∀ i v, z i (A₀ v - lam i • v) + t i (P₀ v) = 0) →
      (∑ i, z i) = 0 → z = 0 ∧ t = 0) :
    ∃ A : V →ₗ[K] V,
      (∀ i, Function.Injective (fun v => (A v - lam i • v,P v))) ∧
      (∀ (z : I → Dual K V) (t : I → Dual K D),
        (∀ i v, z i (A v - lam i • v) + t i (P v) = 0) →
        (∑ i, z i) = 0 → z = 0 ∧ t = 0) := by
  obtain ⟨e,he⟩ := fixedP_reference_domain_change P₀ P h₀ hP
  let A := e.symm.toLinearMap.comp (A₀.comp e.toLinearMap)
  have heP (v : V) : P₀ (e v) = P v := LinearMap.congr_fun he v
  refine ⟨A, ?_, ?_⟩
  · intro i v w hvw
    apply e.injective
    apply hRank₀ i
    apply Prod.ext
    · have hw := congrArg (fun x : V × D => e x.1) hvw
      simpa [A,map_sub,map_smul] using hw
    · have hp := congrArg Prod.snd hvw
      simpa only [heP] using hp
  · intro z t hEq hSum
    let z' : I → Dual K V := fun i => (z i).comp e.symm.toLinearMap
    have hEq' (i : I) (v : V) : z' i (A₀ v - lam i • v) + t i (P₀ v) = 0 := by
      have h := hEq i (e.symm v)
      have hp := heP (e.symm v)
      rw [e.apply_symm_apply] at hp
      simp only [A, comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at h
      simpa only [z', comp_apply, LinearEquiv.coe_toLinearMap, map_sub, map_smul, hp] using h
    have hSum' : ∑ i, z' i = 0 := by
      apply LinearMap.ext
      intro v
      have hz := LinearMap.congr_fun hSum (e.symm v)
      simpa only [LinearMap.sum_apply, LinearMap.zero_apply, z', comp_apply,
        LinearEquiv.coe_toLinearMap] using hz
    obtain ⟨hz,ht⟩ := hDirect₀ z' t hEq' hSum'
    refine ⟨funext fun i => LinearMap.ext fun v => ?_, ht⟩
    have hi := LinearMap.congr_fun (congrFun hz i) (e v)
    simpa only [z', comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply,
      Pi.zero_apply, LinearMap.zero_apply] using hi


#print axioms fixedP_reference_transport_entire_family
end RectangularH3.SharedSpine
