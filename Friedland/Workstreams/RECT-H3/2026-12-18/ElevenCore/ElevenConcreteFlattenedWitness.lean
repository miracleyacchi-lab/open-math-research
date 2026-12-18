import ElevenConcreteBaseEquations

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def flattenedQuotient (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) :=
  (globalQuotient (fun t => blockWidth (typ t)) (concreteQuotientMap typ x)).comp
    (flattenAmbient (fun t => blockWidth (typ t))).symm.toLinearMap

theorem flattenedQuotient_surjective (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) :
    Function.Surjective (flattenedQuotient typ x) := by
  intro v
  obtain ⟨w,hw⟩ := concrete_base_global_surjective typ x v
  exact ⟨flattenAmbient _ w, by simpa [flattenedQuotient] using hw⟩

theorem flattenedQuotient_radial_zero (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) (s : I)
    (j : Fin (8 * blockWidth (typ s) - blockHeight (typ s))) :
    flattenedQuotient typ x
      (coordinateTensor (Fin 8) (Σ t, Fin (blockWidth (typ t)))
        (fun u => coordX x s j.val u.val)
        (flattenColumns _ (columnInsert _ s
          (fun v => coordY x s j.val v.val)))) = 0 := by
  rw [← flatten_insert_pure]
  simpa [flattenedQuotient] using concrete_base_global_zero typ x s j

theorem adjacent_flattened_witness (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      Function.Surjective (flattenedQuotient typ x) ∧
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) = blockHeight (typ s)) ∧
      (∀ s i, Function.Injective (markedEmbedding typ x s i)) ∧
      Function.Surjective ((concreteIncidence typ x).prod
        (concreteMarkedDifferential typ x)) := by
  obtain ⟨x,hd,hi,hj⟩ := adjacent_geometric_witness typ q ht
  refine ⟨x,flattenedQuotient_surjective typ x,hd,hi,?_⟩
  simpa only [concreteIncidence,concreteMarkedDifferential,actualJointDifferential] using hj

#print axioms adjacent_flattened_witness
end RectangularH3.ElevenCore
