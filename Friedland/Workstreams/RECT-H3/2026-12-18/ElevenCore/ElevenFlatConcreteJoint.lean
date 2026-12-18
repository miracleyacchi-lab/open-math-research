import ElevenFlatMarkedTransport

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem adjacent_flat_concrete_joint
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      Function.Surjective (flattenedQuotient typ x) ∧
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) = blockHeight (typ s)) ∧
      (∀ s i, Function.Injective (markedEmbedding typ x s i)) ∧
      Function.Surjective
        ((flatIncidence
          (fun t => blockWidth (typ t))
          (fun t => 8 * blockWidth (typ t) - blockHeight (typ t))
          (concreteQuotientMap typ x)
          (fun s j u => coordX x s j.val u.val)
          (fun s j v => coordY x s j.val v.val)).prod
        (flatMarked
          (fun t => blockWidth (typ t))
          (fun t => 8 * blockWidth (typ t) - blockHeight (typ t))
          (concreteMarkedSpace typ x))) := by
  obtain ⟨x,hF,hd,hi,hj⟩ := adjacent_flattened_witness typ q ht
  refine ⟨x,hF,hd,hi,?_⟩
  apply flat_joint_surjective
  simpa only [actualJointDifferential, concreteIncidence,
    concreteMarkedDifferential] using hj

#print axioms adjacent_flat_concrete_joint

end RectangularH3.ElevenCore
