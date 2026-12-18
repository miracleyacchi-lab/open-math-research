import ElevenActualSurjectivity

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def radialSpan (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) (s : I) :
    Submodule ℂ (Ambient (blockWidth (typ s))) :=
  Submodule.span ℂ (Set.range (fun j : Fin (8*blockWidth (typ s)-blockHeight (typ s)) =>
    pureCoordinates (fun u => coordX x s j.val u.val)
      (fun v => coordY x s j.val v.val)))

abbrev ConcreteQuotient (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) (s : I) :=
  Ambient (blockWidth (typ s)) ⧸ radialSpan typ x s

noncomputable def concreteQuotientMap (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) (s : I) :
    Ambient (blockWidth (typ s)) →ₗ[ℂ] ConcreteQuotient typ x s :=
  (radialSpan typ x s).mkQ

noncomputable def concreteMarkedSpace (typ : I → Fin 5)
    (x : ProductVariable I → ℂ) (s : I) (i : Fin 6) :
    Submodule ℂ (ConcreteQuotient typ x s) :=
  ((concreteQuotientMap typ x s).comp (rowEmbedding (blockWidth (typ s)) i)).range

theorem concrete_joint_surjective
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (hk : ∀ z : GlobalUnknown typ → ℂ, globalBlockOperator typ x z = 0 → z = 0) :
    Function.Surjective (actualJointDifferential
      (fun t => blockWidth (typ t))
      (fun t => 8*blockWidth (typ t)-blockHeight (typ t))
      (concreteQuotientMap typ x)
      (fun s j u => coordX x s j.val u.val)
      (fun s j v => coordY x s j.val v.val)
      (concreteMarkedSpace typ x)) := by
  apply actual_joint_surjective typ x (concreteQuotientMap typ x)
  · intro t
    exact (radialSpan typ x t).mkQ_surjective
  · intro t j
    apply Submodule.Quotient.mk_eq_zero.mpr
    exact Submodule.subset_span ⟨j,rfl⟩
  · intro t i v
    exact ⟨v,rfl⟩
  · exact hk

theorem adjacent_concrete_joint_surjective
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      Function.Surjective (actualJointDifferential
        (fun t => blockWidth (typ t))
        (fun t => 8*blockWidth (typ t)-blockHeight (typ t))
        (concreteQuotientMap typ x)
        (fun s j u => coordX x s j.val u.val)
        (fun s j v => coordY x s j.val v.val)
        (concreteMarkedSpace typ x)) := by
  obtain ⟨x,hk,_⟩ := adjacent_global_kernel typ q ht
  exact ⟨x,concrete_joint_surjective typ x hk⟩

#print axioms adjacent_concrete_joint_surjective

end RectangularH3.ElevenCore
