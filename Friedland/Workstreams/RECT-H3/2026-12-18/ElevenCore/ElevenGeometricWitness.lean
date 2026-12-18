import ElevenAugmentedIndependence

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem adjacent_geometric_witness
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) = blockHeight (typ s)) ∧
      (∀ s i, Function.Injective ((concreteQuotientMap typ x s).comp
        (rowEmbedding (blockWidth (typ s)) i))) ∧
      Function.Surjective (actualJointDifferential
        (fun t => blockWidth (typ t))
        (fun t => 8*blockWidth (typ t)-blockHeight (typ t))
        (concreteQuotientMap typ x)
        (fun s j u => coordX x s j.val u.val)
        (fun s j v => coordY x s j.val v.val)
        (concreteMarkedSpace typ x)) := by
  obtain ⟨x,hk,hr⟩ := adjacent_global_kernel typ q ht
  have hi (s : I) (i : Fin 6) :
      LinearIndependent ℂ (augmentedFamily x s (blockWidth (typ s))
        (blockHeight (typ s)) i) :=
    augmented_independent_of_kernel x s _ _ i (hr s i)
  refine ⟨x, ?_, ?_, concrete_joint_surjective typ x hk⟩
  · intro s
    have hp := radial_independent_of_augmented x s _ _ 0 (hi s 0)
    have hd := radial_quotient_dimension _ hp
    have hh : blockHeight (typ s) ≤ 8*blockWidth (typ s) := by
      generalize typ s = a
      fin_cases a <;> decide
    change Module.finrank ℂ (ConcreteQuotient typ x s) =
      blockHeight (typ s)
    change Module.finrank ℂ (Ambient (blockWidth (typ s)) ⧸
      Submodule.span ℂ (Set.range (radialFamily x s (blockWidth (typ s))
        (blockHeight (typ s))))) = _
    rw [hd]
    omega
  · intro s i
    exact marked_quotient_injective _ i (hi s i)

#print axioms adjacent_geometric_witness

end RectangularH3.ElevenCore
