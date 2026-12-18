import ElevenAllChartBases

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem adjacent_full_adapted_witness
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ (x : ProductVariable I → ℂ)
      (P : ∀ s, Fin 6 → ConcreteQuotient typ x s →ₗ[ℂ]
        (Fin (blockWidth (typ s)) → ℂ)),
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) = blockHeight (typ s)) ∧
      (∀ s i, (P s i).comp (markedEmbedding typ x s i) = LinearMap.id) ∧
      (∀ s i, (concreteMarkedSpace typ x s i).mkQ.comp
        (markedEmbedding typ x s i) = 0) ∧
      Function.Surjective ((concreteIncidence typ x).prod
        (concreteMarkedDifferential typ x)) := by
  obtain ⟨x,hd,hi,hj⟩ := adjacent_geometric_witness typ q ht
  obtain ⟨P,hP,hN⟩ := all_adapted_chart_coordinates typ x hi
  refine ⟨x,P,hd,hP,hN,?_⟩
  simpa only [concreteIncidence, concreteMarkedDifferential,
    actualJointDifferential] using hj

#print axioms adjacent_full_adapted_witness

end RectangularH3.ElevenCore
