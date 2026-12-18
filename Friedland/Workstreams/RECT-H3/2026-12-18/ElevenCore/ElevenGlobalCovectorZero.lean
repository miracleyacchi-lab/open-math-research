import ElevenGlobalCotangent

namespace RectangularH3.ElevenCore

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

theorem global_incidence_covectors_zero
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (F : ∀ t, Ambient (blockWidth (typ t)) →ₗ[ℂ] V t)
    (hF : ∀ t, Function.Surjective (F t))
    (β : ∀ s, Fin (8*blockWidth (typ s)-blockHeight (typ s)) →
      (∀ t, V t) →ₗ[ℂ] ℂ)
    (hk : ∀ z : GlobalUnknown typ → ℂ,
      globalBlockOperator typ x z = 0 → z = 0)
    (hc : ∀ s t, CotangentBlock s t
      (blockWidth (typ s)) (blockHeight (typ s))
      (blockWidth (typ t)) (blockHeight (typ t)) x
      (fun p => pullbackCoordinates (F t)
        (restrictedCovector (fun s => 8*blockWidth (typ s)-blockHeight (typ s))
          β s t p.1) p.2)) :
    ∀ s j, β s j = 0 := by
  let r := fun s => 8*blockWidth (typ s)-blockHeight (typ s)
  let z : GlobalUnknown typ → ℂ := fun p =>
    pullbackCoordinates (F p.2.1)
      (restrictedCovector r β p.1 p.2.1 p.2.2.1) p.2.2.2
  have hz : z = 0 := by
    apply hk
    funext p
    exact congrFun
      (cotangentBlock_matrix_zero _ _ _ _ _ _ x _ (hc p.1 p.2.1)) p.2.2
  apply covector_zero_of_all_restrictions r β
  intro s t j
  apply pullback_zero_of_surjective (F t) (hF t)
  funext p
  exact congrFun hz ⟨s,t,(j,p)⟩

/-- After the incidence covectors vanish, only the marked-output
annihilator remains. Surjectivity onto the actual marked target
eliminates that remaining functional. -/
theorem remaining_marked_covector_zero
    {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (M : U →ₗ[ℂ] W) (hM : Function.Surjective M)
    (γ : W →ₗ[ℂ] ℂ) (hγ : ∀ u, γ (M u) = 0) :
    γ = 0 := by
  ext w
  obtain ⟨u,rfl⟩ := hM w
  exact hγ u

#print axioms global_incidence_covectors_zero
#print axioms remaining_marked_covector_zero

end RectangularH3.ElevenCore
