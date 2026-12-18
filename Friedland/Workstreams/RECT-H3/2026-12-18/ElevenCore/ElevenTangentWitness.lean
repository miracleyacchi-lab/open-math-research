import ElevenGeometricWitness

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def concreteIncidence (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) :=
  globalIncidenceDifferential
    (fun t => blockWidth (typ t))
    (fun t => 8*blockWidth (typ t)-blockHeight (typ t))
    (concreteQuotientMap typ x)
    (fun s j u => coordX x s j.val u.val)
    (fun s j v => coordY x s j.val v.val)

noncomputable def concreteMarkedDifferential (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) :=
  globalMarkedDifferential
    (fun t => blockWidth (typ t))
    (fun t => 8*blockWidth (typ t)-blockHeight (typ t))
    (concreteMarkedSpace typ x)

theorem adjacent_tangent_witness
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) = blockHeight (typ s)) ∧
      (∀ s i, Function.Injective ((concreteQuotientMap typ x s).comp
        (rowEmbedding (blockWidth (typ s)) i))) ∧
      Function.Surjective ((concreteMarkedDifferential typ x).domRestrict
        (concreteIncidence typ x).ker) := by
  obtain ⟨x,hd,hi,hj⟩ := adjacent_geometric_witness typ q ht
  refine ⟨x,hd,hi,?_⟩
  apply marked_direction_in_incidence_kernel
  exact hj

#print axioms adjacent_tangent_witness

end RectangularH3.ElevenCore
