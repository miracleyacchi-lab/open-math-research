import ElevenFiniteTensorCalculus

namespace RectangularH3.ElevenCore

variable {U J K T W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [Fintype J] [Fintype K] [Fintype T]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

noncomputable def coordinateIncidenceDerivative
    (a : T → J → ℂ) (b : T → K → ℂ)
    (F : (J × K → ℂ) →L[ℂ] W)
    (da : T → U →L[ℂ] (J → ℂ))
    (db : T → U →L[ℂ] (K → ℂ))
    (dF : U →L[ℂ] ((J × K → ℂ) →L[ℂ] W)) :
    U →L[ℂ] (T → W) :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.apply ℂ W (coordinateTensor J K (a j) (b j))).comp dF +
      F.comp (((coordinateTensor J K).flip (b j)).comp (da j) +
        (coordinateTensor J K (a j)).comp (db j))

theorem all_coordinate_incidence_strict
    (a : T → J → ℂ) (b : T → K → ℂ)
    (F : (J × K → ℂ) →L[ℂ] W)
    (da : T → U →L[ℂ] (J → ℂ))
    (db : T → U →L[ℂ] (K → ℂ))
    (dF : U →L[ℂ] ((J × K → ℂ) →L[ℂ] W)) :
    HasStrictFDerivAt
      (fun u j => (F + dF u)
        (coordinateTensor J K (a j + da j u) (b j + db j u)))
      (coordinateIncidenceDerivative a b F da db dF) (0 : U) := by
  apply hasStrictFDerivAt_pi.mpr
  intro j
  exact coordinate_incidence_strict (a j) (b j) F (da j) (db j) dF

theorem coordinateIncidenceDerivative_apply
    (a : T → J → ℂ) (b : T → K → ℂ)
    (F : (J × K → ℂ) →L[ℂ] W)
    (da : T → U →L[ℂ] (J → ℂ))
    (db : T → U →L[ℂ] (K → ℂ))
    (dF : U →L[ℂ] ((J × K → ℂ) →L[ℂ] W))
    (u : U) (j : T) :
    coordinateIncidenceDerivative a b F da db dF u j =
      dF u (coordinateTensor J K (a j) (b j)) +
      F (coordinateTensor J K (da j u) (b j) +
         coordinateTensor J K (a j) (db j u)) := by
  rfl

#print axioms all_coordinate_incidence_strict
end RectangularH3.ElevenCore
