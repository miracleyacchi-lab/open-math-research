import ElevenFlatConcreteJoint

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Analytic bridge at the concrete witness. Coordinate compatibility
is explicit; no independent surjectivity assumption is needed. -/
theorem concrete_fiber_bridge
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    {U A B C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace A] [CompleteSpace B]
    (f : U → A) (M : U →L[ℂ] B) (R : U →L[ℂ] C)
    (P : C) (mul : B →L[ℂ] C →L[ℂ] B)
    (D : U →L[ℂ] A)
    (hf : f 0 = 0) (hd : HasStrictFDerivAt f D 0)
    (hs : Function.Surjective ((concreteIncidence typ x).prod
      (concreteMarkedDifferential typ x)))
    (lift : ∀ d : GlobalVariation (V := ConcreteQuotient typ x)
        (fun t => blockWidth (typ t))
        (fun t => 8 * blockWidth (typ t) - blockHeight (typ t)), U)
    (a : (∀ s, Fin (8 * blockWidth (typ s) - blockHeight (typ s)) →
        ∀ t, ConcreteQuotient typ x t) → A)
    (b : GlobalQuotientMarkedOutput (fun t => blockWidth (typ t))
        (concreteMarkedSpace typ x) → B)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hD : ∀ d, D (lift d) = a (concreteIncidence typ x d))
    (hM : ∀ d, M (lift d) = b (concreteMarkedDifferential typ x d))
    (S : Set U) (hS : S ∈ 𝓝 (0 : U)) :
    {L : B | ∃ u ∈ S, f u = 0 ∧ M u = mul L (P + R u)} ∈ 𝓝 (0 : B) := by
  have hj : Function.Surjective (D.prod M) := by
    intro z
    obtain ⟨c,hc⟩ := ha z.1
    obtain ⟨m,hm⟩ := hb z.2
    obtain ⟨d,he⟩ := hs (c,m)
    refine ⟨lift d,?_⟩
    apply Prod.ext
    · exact (hD d).trans ((congrArg a (congrArg Prod.fst he)).trans hc)
    · exact (hM d).trans ((congrArg b (congrArg Prod.snd he)).trans hm)
  have hp : HasStrictFDerivAt (fun u => P + R u) R 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) P).add R.hasStrictFDerivAt
  exact restricted_polynomial_graph_fiber f M (fun u => P + R u)
    mul 0 D M R hf (map_zero M) hd M.hasStrictFDerivAt hp hj S hS

#print axioms concrete_fiber_bridge
end RectangularH3.ElevenCore
