import ElevenMarkedFactors

namespace RectangularH3.ElevenCore

/-- At a partition of the nodes, the differential of the product
evaluation is onto whenever the evaluations on each factor can be
prescribed independently. -/
theorem scalar_transverse
    (z : Fin 13 → ℂ) (x : Fin 9 → ℂ) (y : Fin 6 → ℂ)
    (I : Finset (Fin 13))
    (hx : ∀ j ∈ I, (∑ i, x i * z j ^ i.val) = 0)
    (hy : ∀ j ∉ I, (∑ i, y i * z j ^ i.val) = 0)
    (hyn : ∀ j ∈ I, (∑ i, y i * z j ^ i.val) ≠ 0)
    (hxn : ∀ j ∉ I, (∑ i, x i * z j ^ i.val) ≠ 0)
    (hX : ∀ c : Fin 13 → ℂ, ∃ u : Fin 9 → ℂ,
      ∀ j ∈ I, (∑ i, u i * z j ^ i.val) = c j)
    (hY : ∀ c : Fin 13 → ℂ, ∃ v : Fin 6 → ℂ,
      ∀ j ∉ I, (∑ i, v i * z j ^ i.val) = c j) :
    Function.Surjective (fun d : (Fin 9 → ℂ) × (Fin 6 → ℂ) =>
      scalarEvaluation z (scalarProduct d.1 y + scalarProduct x d.2)) := by
  classical
  intro c
  obtain ⟨u,hu⟩ := hX (fun j => c j / (∑ i, y i * z j ^ i.val))
  obtain ⟨v,hv⟩ := hY (fun j => c j / (∑ i, x i * z j ^ i.val))
  refine ⟨(u,v),?_⟩
  funext j
  rw [map_add]
  change scalarEvaluation z (scalarProduct u y) j +
    scalarEvaluation z (scalarProduct x v) j = c j
  rw [scalarEvaluation_product,scalarEvaluation_product]
  by_cases hj : j ∈ I
  · rw [hx j hj,hu j hj,zero_mul,add_zero]
    exact div_mul_cancel₀ _ (hyn j hj)
  · rw [hy j hj,hv j hj,mul_zero,zero_add,mul_comm]
    exact div_mul_cancel₀ _ (hxn j hj)

#print axioms scalar_transverse
end RectangularH3.ElevenCore
