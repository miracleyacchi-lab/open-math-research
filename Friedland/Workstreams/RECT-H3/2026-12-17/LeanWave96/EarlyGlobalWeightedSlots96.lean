import EarlyWeightedSlots96

namespace RectangularH3.EarlyTransport46

/-- The fibre load bounds of one receiver are realized simultaneously,
without changing any actual cyclic slot: weights in different slots
automatically have disjoint physical capacity addresses. -/
theorem exact_weighted_slot_addresses96 {C : Type*} [Fintype C] (Q w : C → ℕ)
    {e K : ℕ} (he : 0<e)
    (hK : (∑ j, w j * ((Q j+e-1)/e)) ≤ K) :
    ∃ assign : cyclicClassUnits96 Q w ↪ Fin e × Fin K,
      ∀ u, (assign u).1 = cyclicClassSlot96 he u := by
  classical
  have hf (z : Fin e) :
      Nonempty ({u : cyclicClassUnits96 Q w // cyclicClassSlot96 he u = z} ↪ Fin K) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (weighted_cyclic_capacity96 Q w he z).trans hK
  let f (z : Fin e) := Classical.choice (hf z)
  let eq := (Equiv.sigmaFiberEquiv (fun u : cyclicClassUnits96 Q w => cyclicClassSlot96 he u)).symm
  let lift : (Σ z : Fin e, {u : cyclicClassUnits96 Q w // cyclicClassSlot96 he u = z}) ↪
      (Σ z : Fin e, Fin K) := Function.Embedding.sigmaMap (Function.Embedding.refl (Fin e)) f
  let pair : (Σ _z : Fin e, Fin K) ≃ Fin e × Fin K :=
    Equiv.sigmaEquivProdOfEquiv (fun _ => Equiv.refl _)
  exact ⟨eq.toEmbedding.trans (lift.trans pair.toEmbedding),fun _ => rfl⟩

#print axioms exact_weighted_slot_addresses96
end RectangularH3.EarlyTransport46
