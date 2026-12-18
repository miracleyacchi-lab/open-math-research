import ElevenActualStrictExpansion

namespace RectangularH3.ElevenCore

noncomputable def coordinateTensor (J K : Type*) [Fintype J] [Fintype K] :
    (J → ℂ) →L[ℂ] (K → ℂ) →L[ℂ] (J × K → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ContinuousLinearMap.pi fun p : J × K =>
        a p.1 • ContinuousLinearMap.proj p.2
      map_add' := by
        intro a b
        ext v p
        simp [add_mul]
      map_smul' := by
        intro c a
        ext v p
        simp [mul_assoc] }

@[simp] theorem coordinateTensor_apply
    {J K : Type*} [Fintype J] [Fintype K]
    (a : J → ℂ) (b : K → ℂ) (p : J × K) :
    coordinateTensor J K a b p = a p.1 * b p.2 := by
  rfl

theorem coordinate_incidence_strict
    {U J K W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [Fintype K]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (a : J → ℂ) (b : K → ℂ)
    (F : (J × K → ℂ) →L[ℂ] W)
    (da : U →L[ℂ] (J → ℂ)) (db : U →L[ℂ] (K → ℂ))
    (dF : U →L[ℂ] ((J × K → ℂ) →L[ℂ] W)) :
    HasStrictFDerivAt
      (fun u => (F + dF u) (coordinateTensor J K (a + da u) (b + db u)))
      (((ContinuousLinearMap.apply ℂ W (coordinateTensor J K a b)).comp dF) +
        F.comp (((coordinateTensor J K).flip b).comp da +
          (coordinateTensor J K a).comp db)) (0 : U) := by
  have ha : HasStrictFDerivAt (fun u => a + da u) da 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) a).add da.hasStrictFDerivAt
  have hb : HasStrictFDerivAt (fun u => b + db u) db 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) b).add db.hasStrictFDerivAt
  have hf : HasStrictFDerivAt (fun u => F + dF u) dF 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) F).add dF.hasStrictFDerivAt
  have ht := ((coordinateTensor J K).hasStrictFDerivAt.comp 0 ha).clm_apply hb
  convert hf.clm_apply ht using 1
  ext u
  simp [ContinuousLinearMap.comp_apply, add_comm]

#print axioms coordinate_incidence_strict
end RectangularH3.ElevenCore
