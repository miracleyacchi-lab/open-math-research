import ElevenMarkedDenominator

namespace RectangularH3.ElevenCore

theorem six_graph_fiber_with_minors
    {U A J K T : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [CompleteSpace A]
    [Fintype J] [DecidableEq J] [Fintype K] [Fintype T]
    (f : U → A)
    (N : U →L[ℂ] (Fin 6 → Matrix K J ℂ))
    (R : U →L[ℂ] (Fin 6 → Matrix J J ℂ))
    (P : Fin 6 → Matrix J J ℂ)
    (mul : (Fin 6 → Matrix K J ℂ) →L[ℂ]
      (Fin 6 → Matrix J J ℂ) →L[ℂ] (Fin 6 → Matrix K J ℂ))
    (hmul : ∀ L Q i, mul L Q i = L i * Q i)
    (D : U →L[ℂ] A)
    (hf : f 0 = 0) (hd : HasStrictFDerivAt f D 0)
    (hs : Function.Surjective (D.prod N))
    (hp : ∀ i, P i = 1)
    (hc : ∀ i, ContinuousAt (fun u => (P i + R u i).det) 0)
    (m : T → U → ℂ)
    (hmc : ∀ j, ContinuousAt (m j) 0)
    (hmn : ∀ j, m j 0 ≠ 0) :
    {L : Fin 6 → Matrix K J ℂ | ∃ u : U,
      f u = 0 ∧ (∀ j, m j u ≠ 0) ∧
      (∀ i, (P i + R u i).det ≠ 0 ∧
        N u i * (P i + R u i)⁻¹ = L i)} ∈ 𝓝 0 := by
  let S : Set U := {u | ∀ i, (P i + R u i).det ≠ 0} ∩
    {u | ∀ j, m j u ≠ 0}
  have hS : S ∈ 𝓝 (0 : U) := by
    apply Filter.inter_mem
    · apply six_denominators_neighborhood (fun i u => P i + R u i) 0 hc
      intro i
      simp [hp i]
    · exact finite_minors_neighborhood m 0 hmc hmn
  have hR : HasStrictFDerivAt (fun u => P + R u) R 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) P).add R.hasStrictFDerivAt
  have h := restricted_polynomial_graph_fiber f N (fun u => P + R u)
    mul 0 D N R hf (map_zero N) hd N.hasStrictFDerivAt hR hs S hS
  apply Filter.mem_of_superset h
  rintro L ⟨u,hu,hf',he⟩
  refine ⟨u,hf',hu.2,?_⟩
  intro i
  refine ⟨hu.1 i,?_⟩
  apply (affine_graph_constraint (N u i) (L i) (P i + R u i) (hu.1 i)).mp
  exact (congrFun he i).trans (hmul L (P + R u) i)

#print axioms six_graph_fiber_with_minors
end RectangularH3.ElevenCore
