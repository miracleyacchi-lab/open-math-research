import ElevenFlatRadialBasis

namespace RectangularH3.ElevenCore

/-- An independent family of the exact nullity contained in the kernel
is a basis of that kernel. Applies also to every nearby incidence point. -/
theorem radial_span_eq_kernel_of_count
    {W V J : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype J]
    (F : W →ₗ[ℂ] V) (p : J → W)
    (hF : Function.Surjective F)
    (hp : LinearIndependent ℂ p)
    (hz : ∀ j, F (p j) = 0)
    (hc : Fintype.card J + Module.finrank ℂ V =
      Module.finrank ℂ W) :
    Submodule.span ℂ (Set.range p) = F.ker := by
  classical
  have hle : Submodule.span ℂ (Set.range p) ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (hz j)
  have hs : Module.finrank ℂ (Submodule.span ℂ (Set.range p)) =
      Fintype.card J := hp.finrank_span_eq_card
  have hr := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hF, Submodule.finrank_top] at hr
  apply Submodule.eq_of_le_of_finrank_le hle
  omega

/-- In the concrete eight-row ambient space the generator count is
exactly 8B-H, independently of the chosen local coordinates. -/
theorem eight_row_radial_kernel
    (B H : ℕ) (hh : H ≤ 8*B)
    (F : (Fin 8 × Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ))
    (x : Fin (8*B-H) → Fin 8 → ℂ)
    (y : Fin (8*B-H) → Fin B → ℂ)
    (hF : Function.Surjective F)
    (hp : LinearIndependent ℂ (fun j p => x j p.1 * y j p.2))
    (hz : ∀ j, F (fun p => x j p.1 * y j p.2) = 0) :
    Submodule.span ℂ (Set.range (fun j p => x j p.1 * y j p.2)) =
      F.ker := by
  apply radial_span_eq_kernel_of_count F _ hF hp hz
  simp [Module.finrank_pi]
  omega

#print axioms radial_span_eq_kernel_of_count
#print axioms eight_row_radial_kernel

end RectangularH3.ElevenCore
