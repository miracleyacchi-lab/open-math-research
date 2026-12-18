import ElevenChartBasis

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def markedEmbedding (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) (s : I) (i : Fin 6) :=
  (concreteQuotientMap typ x s).comp (rowEmbedding (blockWidth (typ s)) i)

theorem all_adapted_chart_coordinates
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (hi : ∀ s i, Function.Injective (markedEmbedding typ x s i)) :
    ∃ P : ∀ s, Fin 6 → ConcreteQuotient typ x s →ₗ[ℂ]
        (Fin (blockWidth (typ s)) → ℂ),
      (∀ s i, (P s i).comp (markedEmbedding typ x s i) = LinearMap.id) ∧
      (∀ s i, (concreteMarkedSpace typ x s i).mkQ.comp
        (markedEmbedding typ x s i) = 0) := by
  classical
  choose P hP using fun s i => adapted_chart_coordinates
    (markedEmbedding typ x s i) (hi s i)
  refine ⟨P,hP,?_⟩
  intro s i
  exact (adapted_chart_base (markedEmbedding typ x s i) (P s i) (hP s i)).2

theorem adjacent_adapted_tangent_witness
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ (x : ProductVariable I → ℂ)
      (P : ∀ s, Fin 6 → ConcreteQuotient typ x s →ₗ[ℂ]
        (Fin (blockWidth (typ s)) → ℂ)),
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) = blockHeight (typ s)) ∧
      (∀ s i, (P s i).comp (markedEmbedding typ x s i) = LinearMap.id) ∧
      (∀ s i, (concreteMarkedSpace typ x s i).mkQ.comp
        (markedEmbedding typ x s i) = 0) ∧
      Function.Surjective ((concreteMarkedDifferential typ x).domRestrict
        (concreteIncidence typ x).ker) := by
  obtain ⟨x,hd,hi,hs⟩ := adjacent_tangent_witness typ q ht
  obtain ⟨P,hP,hN⟩ := all_adapted_chart_coordinates typ x hi
  exact ⟨x,P,hd,hP,hN,hs⟩

#print axioms adjacent_adapted_tangent_witness

end RectangularH3.ElevenCore
