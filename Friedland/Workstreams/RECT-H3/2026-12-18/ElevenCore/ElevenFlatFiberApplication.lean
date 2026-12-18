import ElevenConcreteFiberBridge

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem flat_fiber_application
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    {U A B C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace A] [CompleteSpace B]
    (f : U → A) (D : U →L[ℂ] A) (M : U →L[ℂ] B)
    (R : U →L[ℂ] C) (P : C) (mul : B →L[ℂ] C →L[ℂ] B)
    (hf : f 0 = 0) (hd : HasStrictFDerivAt f D 0)
    (hs : Function.Surjective ((concreteIncidence typ x).prod
      (concreteMarkedDifferential typ x)))
    (e : GlobalVariation (V := ConcreteQuotient typ x)
      (fun t => blockWidth (typ t))
      (fun t => 8 * blockWidth (typ t) - blockHeight (typ t)) ≃ₗ[ℂ] U)
    (a : (∀ s, Fin (8 * blockWidth (typ s) - blockHeight (typ s)) →
      ∀ t, ConcreteQuotient typ x t) ≃ₗ[ℂ] A)
    (b : GlobalQuotientMarkedOutput (fun t => blockWidth (typ t))
      (concreteMarkedSpace typ x) ≃ₗ[ℂ] B)
    (hD : D.toLinearMap = a.toLinearMap.comp
      ((concreteIncidence typ x).comp e.symm.toLinearMap))
    (hM : M.toLinearMap = b.toLinearMap.comp
      ((concreteMarkedDifferential typ x).comp e.symm.toLinearMap))
    (S : Set U) (hS : S ∈ 𝓝 (0 : U)) :
    {L : B | ∃ u ∈ S, f u = 0 ∧ M u = mul L (P + R u)} ∈ 𝓝 (0 : B) := by
  apply concrete_fiber_bridge typ x f M R P mul D hf hd hs e a b
    a.surjective b.surjective
  · intro d
    change D.toLinearMap (e d) = _
    rw [hD]
    simp
  · intro d
    change M.toLinearMap (e d) = _
    rw [hM]
    simp
  · exact hS

#print axioms flat_fiber_application
end RectangularH3.ElevenCore
