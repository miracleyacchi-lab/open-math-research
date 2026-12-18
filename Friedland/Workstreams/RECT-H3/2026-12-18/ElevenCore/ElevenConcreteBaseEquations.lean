import ElevenJointCoordinateFiber

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem concrete_base_radial_zero
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (s : I) (j : Fin (8 * blockWidth (typ s) - blockHeight (typ s))) :
    concreteQuotientMap typ x s
      (pureCoordinates (fun u => coordX x s j.val u.val)
        (fun v => coordY x s j.val v.val)) = 0 := by
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact Submodule.subset_span ⟨j,rfl⟩

theorem concrete_base_global_zero
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (s : I) (j : Fin (8 * blockWidth (typ s) - blockHeight (typ s))) :
    globalQuotient (fun t => blockWidth (typ t)) (concreteQuotientMap typ x)
      (blockInsert (fun t => blockWidth (typ t)) s
        (pureCoordinates (fun u => coordX x s j.val u.val)
          (fun v => coordY x s j.val v.val))) = 0 := by
  classical
  funext t
  by_cases h : t = s
  · subst t
    simpa [globalQuotient,blockInsert] using concrete_base_radial_zero typ x s j
  · simp [globalQuotient,blockInsert,Pi.single_eq_of_ne h]

theorem concrete_base_global_surjective
    (typ : I → Fin 5) (x : ProductVariable I → ℂ) :
    Function.Surjective
      (globalQuotient (fun t => blockWidth (typ t)) (concreteQuotientMap typ x)) := by
  apply globalQuotient_surjective
  intro s
  exact (radialSpan typ x s).mkQ_surjective

#print axioms concrete_base_global_zero
#print axioms concrete_base_global_surjective
end RectangularH3.ElevenCore
