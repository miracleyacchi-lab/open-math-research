import ElevenBlockFamily

namespace RectangularH3.ElevenCore
open scoped BigOperators

theorem adjacent_radial_joint_witness
    {I : Type*} [Fintype I] [DecidableEq I]
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      (∀ s, LinearIndependent ℂ
        (radialFamily x s (blockWidth (typ s)) (blockHeight (typ s)))) ∧
      (∀ s, Module.finrank ℂ (ConcreteQuotient typ x s) =
        blockHeight (typ s)) ∧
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
  have hp (s : I) := radial_independent_of_augmented x s _ _ 0 (hi s 0)
  refine ⟨x,hp,?_,?_,concrete_joint_surjective typ x hk⟩
  · intro s
    have hd := radial_quotient_dimension _ (hp s)
    have hh : blockHeight (typ s) ≤ 8*blockWidth (typ s) := by
      generalize typ s = a
      fin_cases a <;> decide
    change Module.finrank ℂ (Ambient (blockWidth (typ s)) ⧸
      Submodule.span ℂ (Set.range (radialFamily x s (blockWidth (typ s))
        (blockHeight (typ s))))) = _
    rw [hd]
    omega
  · intro s i
    exact marked_quotient_injective _ i (hi s i)

#print axioms adjacent_radial_joint_witness

end RectangularH3.ElevenCore
