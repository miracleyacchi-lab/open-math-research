import ElevenParameterizedFiber

namespace RectangularH3.ElevenCore

/-- Coordinate-free polynomial graph constraint, with the matrix
multiplication supplied as a continuous bilinear map. -/
theorem polynomial_graph_fiber
    {U A B C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace A] [CompleteSpace B]
    (f : U → A) (N : U → B) (P : U → C)
    (mul : B →L[ℂ] C →L[ℂ] B)
    (x : U) (D : U →L[ℂ] A) (M : U →L[ℂ] B)
    (R : U →L[ℂ] C)
    (hf : f x = 0) (hn : N x = 0)
    (hD : HasStrictFDerivAt f D x)
    (hM : HasStrictFDerivAt N M x)
    (hR : HasStrictFDerivAt P R x)
    (hs : Function.Surjective (D.prod M)) :
    {L : B | ∃ u : U, f u = 0 ∧ N u = mul L (P u)} ∈ 𝓝 (0 : B) := by
  let p := ContinuousLinearMap.fst ℂ U B
  let q := ContinuousLinearMap.snd ℂ U B
  have hd : HasStrictFDerivAt (fun z : U × B => f z.1)
      (D.comp p) (x,0) := hD.comp _ p.hasStrictFDerivAt
  have hm : HasStrictFDerivAt (fun z : U × B => N z.1)
      (M.comp p) (x,0) := hM.comp _ p.hasStrictFDerivAt
  have hr : HasStrictFDerivAt (fun z : U × B => P z.1)
      (R.comp p) (x,0) := hR.comp _ p.hasStrictFDerivAt
  have hmul := (mul.hasStrictFDerivAt.comp (x,0) q.hasStrictFDerivAt).clm_apply hr
  let E : B →L[ℂ] A × B :=
    (0 : B →L[ℂ] A).prod (-(mul.flip (P x)))
  have hj : HasStrictFDerivAt
      (fun z : U × B => (f z.1, N z.1 - mul z.2 (P z.1)))
      ((D.prod M).comp p + E.comp q) (x,0) := by
    convert hd.prodMk (hm.sub hmul) using 1
    ext z <;> simp [E,p,q,ContinuousLinearMap.comp_apply]
  have hh := parameterized_fiber_neighborhood
    (fun z : U × B => (f z.1,N z.1 - mul z.2 (P z.1)))
    x (D.prod M) E (by simp [hf,hn]) hj hs
  apply Filter.mem_of_superset hh
  rintro L ⟨u,hu⟩
  exact ⟨u,congrArg Prod.fst hu,sub_eq_zero.mp (congrArg Prod.snd hu)⟩

#print axioms polynomial_graph_fiber

end RectangularH3.ElevenCore
