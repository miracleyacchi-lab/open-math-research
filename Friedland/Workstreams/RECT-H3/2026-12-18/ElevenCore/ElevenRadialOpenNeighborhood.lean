import ElevenRadialKernelClosure

namespace RectangularH3.ElevenCore
open scoped Topology

/-- A finite collection of continuous nonzero minors remains nonzero
on a common neighborhood of the base point. -/
theorem radial_minor_neighborhood
    {U J : Type*} [TopologicalSpace U] [Fintype J]
    (x : U) (m : J → U → ℂ)
    (hm : ∀ j, Continuous (m j))
    (hn : ∀ j, m j x ≠ 0) :
    {u | ∀ j, m j u ≠ 0} ∈ 𝓝 x := by
  classical
  have ho : IsOpen (⋂ j, {u | m j u ≠ 0}) := by
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_ne (hm j) continuous_const
  have hx : x ∈ ⋂ j, {u | m j u ≠ 0} := by
    simpa only [Set.mem_iInter, Set.mem_setOf_eq] using hn
  have hh := ho.mem_nhds hx
  simpa only [Set.mem_iInter, Set.mem_setOf_eq] using hh

/-- On an incidence fiber, any neighborhood certified by rank minors
gives actual product-generated kernels, not just a dimension estimate. -/
theorem radial_kernel_on_minor_neighborhood
    {U J : Type*} [TopologicalSpace U] [Fintype J]
    (u₀ : U) (B H : ℕ) (hh : H ≤ 8*B)
    (F : U → (Fin 8 × Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ))
    (x : U → Fin (8*B-H) → Fin 8 → ℂ)
    (y : U → Fin (8*B-H) → Fin B → ℂ)
    (m : J → U → ℂ)
    (hm : ∀ j, Continuous (m j))
    (hn : ∀ j, m j u₀ ≠ 0)
    (hF : ∀ u, (∀ j, m j u ≠ 0) → Function.Surjective (F u))
    (hp : ∀ u, (∀ j, m j u ≠ 0) →
      LinearIndependent ℂ (fun j p => x u j p.1 * y u j p.2)) :
    ∃ S : Set U, S ∈ 𝓝 u₀ ∧ ∀ u ∈ S,
      (∀ j, F u (fun p => x u j p.1 * y u j p.2) = 0) →
      Submodule.span ℂ (Set.range (fun j p => x u j p.1 * y u j p.2)) =
        (F u).ker := by
  refine ⟨{u | ∀ j, m j u ≠ 0},
    radial_minor_neighborhood u₀ m hm hn, ?_⟩
  intro u hu hz
  exact eight_row_radial_kernel B H hh (F u) (x u) (y u)
    (hF u hu) (hp u hu) hz

#print axioms radial_minor_neighborhood
#print axioms radial_kernel_on_minor_neighborhood

end RectangularH3.ElevenCore
