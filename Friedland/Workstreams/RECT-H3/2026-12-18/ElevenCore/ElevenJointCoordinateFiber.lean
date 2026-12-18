import ElevenFlattenDerivative

namespace RectangularH3.ElevenCore

theorem joint_coordinate_fiber
    {U J K T W B C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [Fintype K] [Fintype T]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (a : T → J → ℂ) (b : T → K → ℂ)
    (F : (J × K → ℂ) →L[ℂ] W)
    (da : T → U →L[ℂ] (J → ℂ))
    (db : T → U →L[ℂ] (K → ℂ))
    (dF : U →L[ℂ] ((J × K → ℂ) →L[ℂ] W))
    (M : U →L[ℂ] B) (R : U →L[ℂ] C) (P₀ : C)
    (mul : B →L[ℂ] C →L[ℂ] B)
    (hf : ∀ j, F (coordinateTensor J K (a j) (b j)) = 0)
    (hs : Function.Surjective ((coordinateIncidenceDerivative a b F da db dF).prod M))
    (S : Set U) (hS : S ∈ 𝓝 (0 : U)) :
    {L : B | ∃ u ∈ S,
      (∀ j, (F + dF u) (coordinateTensor J K (a j + da j u) (b j + db j u)) = 0) ∧
      M u = mul L (P₀ + R u)} ∈ 𝓝 (0 : B) := by
  let f := fun u j => (F + dF u)
    (coordinateTensor J K (a j + da j u) (b j + db j u))
  have hz : f 0 = 0 := by
    funext j
    simpa [f] using hf j
  have hp : HasStrictFDerivAt (fun u => P₀ + R u) R 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) P₀).add R.hasStrictFDerivAt
  have hh := restricted_polynomial_graph_fiber f M (fun u => P₀ + R u)
    mul 0 (coordinateIncidenceDerivative a b F da db dF) M R
    hz (map_zero M) (all_coordinate_incidence_strict a b F da db dF)
    M.hasStrictFDerivAt hp hs S hS
  apply Filter.mem_of_superset hh
  rintro L ⟨u,hu,hinc,hmark⟩
  exact ⟨u,hu,fun j => congrFun hinc j,hmark⟩

#print axioms joint_coordinate_fiber
end RectangularH3.ElevenCore
