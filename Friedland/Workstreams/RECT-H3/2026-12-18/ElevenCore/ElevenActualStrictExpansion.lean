import ElevenProductExpansion

namespace RectangularH3.ElevenCore

/-- Strict differentiation of the actual cubic incidence pattern.
The two bilinear maps represent tensor multiplication and evaluation
of a varying quotient map, respectively. -/
theorem incidence_bilinear_strict
    {U A B C F W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (tensor : A →L[ℂ] B →L[ℂ] C)
    (eval : F →L[ℂ] C →L[ℂ] W)
    (a : A) (b : B) (f : F)
    (da : U →L[ℂ] A) (db : U →L[ℂ] B)
    (df : U →L[ℂ] F) :
    HasStrictFDerivAt
      (fun u => eval (f + df u) (tensor (a + da u) (b + db u)))
      ((eval.flip (tensor a b)).comp df +
        (eval f).comp ((tensor.flip b).comp da + (tensor a).comp db))
      (0 : U) := by
  have ha : HasStrictFDerivAt (fun u => a + da u) da 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) a).add
      da.hasStrictFDerivAt
  have hb : HasStrictFDerivAt (fun u => b + db u) db 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) b).add
      db.hasStrictFDerivAt
  have hf : HasStrictFDerivAt (fun u => f + df u) df 0 := by
    simpa using (hasStrictFDerivAt_const (x := (0 : U)) f).add
      df.hasStrictFDerivAt
  have ht := (tensor.hasStrictFDerivAt.comp 0 ha).clm_apply hb
  have he := (eval.hasStrictFDerivAt.comp 0 hf).clm_apply ht
  convert he using 1
  ext u
  simp [ContinuousLinearMap.comp_apply, add_comm, add_left_comm, add_assoc]

#print axioms incidence_bilinear_strict
end RectangularH3.ElevenCore
