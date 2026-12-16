import ContactProjectedRecord

/-! A rank-chart jet in CROSS_COST §3. In a moving chart the restriction
of the fixed quotient by T to a graph parametrization of S factors
through its constant-rank pivot space. Differentiating that factorization
produces a section through every vector in S∩T. -/

namespace RectangularH3.Contact
variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

theorem rankChart_graph_section (S T : Submodule K V) (D : V →ₗ[K] V)
    (q : V →ₗ[K] W) (hq : LinearMap.ker q = T)
    (L₀ L₁ : U →ₗ[K] W) (R₀ R₁ : S →ₗ[K] U)
    (hL : Function.Injective L₀) (hR : Function.Surjective R₀)
    (h₀ : q.comp S.subtype = L₀.comp R₀)
    (h₁ : q.comp (D.comp S.subtype) = L₁.comp R₀ + L₀.comp R₁) :
    ∀ x ∈ S ⊓ T, ∃ y ∈ T, y - D x ∈ S := by
  intro x hx
  let xs : S := ⟨x,hx.1⟩
  have hqx : q x = 0 := LinearMap.mem_ker.mp (hq ▸ hx.2)
  have hv₀ := DFunLike.congr_fun h₀ xs
  change q x = L₀ (R₀ xs) at hv₀
  have hR₀ : R₀ xs = 0 := hL (by rw [← hv₀,hqx,map_zero])
  obtain ⟨u,hu⟩ := hR (R₁ xs)
  have hv₁ := DFunLike.congr_fun h₁ xs
  change q (D x) = L₁ (R₀ xs) + L₀ (R₁ xs) at hv₁
  rw [hR₀,map_zero,zero_add,← hu] at hv₁
  have hqu := DFunLike.congr_fun h₀ u
  change q u.val = L₀ (R₀ u) at hqu
  refine ⟨D x - u.val, ?_, ?_⟩
  · rw [← hq]
    apply LinearMap.mem_ker.mpr
    rw [map_sub,hv₁,hqu,sub_self]
  · have hn : D x - u.val - D x = -u.val := by abel
    rw [hn]
    exact S.neg_mem u.property

#print axioms rankChart_graph_section
end RectangularH3.Contact
