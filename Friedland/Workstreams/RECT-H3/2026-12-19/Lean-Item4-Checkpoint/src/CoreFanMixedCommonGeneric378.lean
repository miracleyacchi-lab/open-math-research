import CoreFanMixedCommonTangent377
import CoreFanMixedMovingGuard375

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix Module LinearMap RectangularH3.Contact RectangularH3.Projective.MotionLift
noncomputable section

private theorem mixed_pair_range_eval378 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r)
    (v y : PairArm300 a b → ℂ)
    (hv : v ∈ LinearMap.ker (literalBorderFirst365 m T i))
    (hy : y ∈ LinearMap.range (fixedPairMatrix364 m i*T).mulVecLin) :
    y ⬝ᵥ v=0 := by
  let X := literalPairMatrix362 m i
  have hQ : fixedPairMatrix364 m i=X.transpose := rfl
  have hv' : T.transpose *ᵥ (X *ᵥ v)=0 := by
    apply (dotProductEquiv ℂ (Fin c)).injective
    have h := LinearMap.mem_ker.mp hv
    simpa only [literalBorderFirst365,LinearMap.comp_apply,Matrix.mulVecLin_apply,
      LinearEquiv.coe_coe,map_zero,X] using h
  obtain ⟨u,hu⟩ := hy
  change (fixedPairMatrix364 m i*T) *ᵥ u=y at hu
  have hT : (X *ᵥ v) ᵥ* T=T.transpose *ᵥ (X *ᵥ v) := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose T.transpose (X *ᵥ v)
  rw [← hu,hQ,← Matrix.mulVec_mulVec,dotProduct_comm,dotProduct_mulVec,
    Matrix.vecMul_transpose,dotProduct_mulVec,hT,hv',zero_dotProduct]

set_option maxHeartbeats 1500000 in
/-- The common radical of the original support is a theorem on one
genuine raw Gram principal open. All directions differentiate the
actual literal incidence with zero physical conormal derivative. -/
theorem mixed_common_radical_generic378 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (i : Fin r)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix _root_.id
        (s ∘ Sum.inl)).mulVec) :
    ∃ g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, g≠0 ∧ mixedCommonOnGram374 s i g := by
  classical
  let A := (literalJacPoly294 a b c r).map
    (rename Sum.inl : MvPolynomial (Arm293 a b c r) ℂ →ₐ[ℂ] MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
  have hA (x : Arm293 a b c r ⊕ J → ℂ) :
      A.map (eval x)=literalJac293 (literalMarkOf294 (x ∘ Sum.inl)) := by
    rw [← eval_literalJac294]
    ext p q
    simp [A,eval_rename]
  obtain ⟨n,hUpper,p,hp,hAt⟩ := fan_global_rank_open306 A
  obtain ⟨q,hq,hRankArc⟩ := mixed_moving_pair_rank_guard375 s i
  obtain ⟨z,hz,hzAt⟩ := fan_raw_word_den_open307 s hSeed
  refine ⟨p*(q*z),mul_ne_zero hp (mul_ne_zero hq hz),?_⟩
  intro m T x hx hMark hWord u hu η hη v hv
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hx
  have hD := hzAt x hx.2.2
  have hD₀ : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0))
      (fanRawPolyDen307 s)=eval x (fanRawPolyDen307 s) := by
    simp only [fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307,hMark]
    rfl
  have hMax (m' : Mark293 a b c r) : (literalJac293 m').rank≤(literalJac293 m).rank := by
    have h' := hUpper (Sum.elim (literalMarkPack294 m') (fun _ : J => 0))
    change _ ≤ n at h'
    rw [hA,show (Sum.elim (literalMarkPack294 m') (fun _ : J => 0)) ∘ Sum.inl =
        literalMarkPack294 m' from rfl,literalMarkOf_pack294] at h'
    have h'' := hAt x hx.1
    dsimp only at h''
    rw [hA,hMark,literalMarkOf_pack294] at h''
    exact h'.trans h''.symm.le
  have hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 := by
    have hh := fan_raw_word_literal_kernel307 s x (hR (x ∘ Sum.inl)) hD
    rw [eval_literalJac294,hMark,literalMarkOf_pack294,hWord] at hh
    exact hh
  obtain ⟨v₀,hη₀,hV⟩ := mixed_common_tangent377 m T i η hη
  obtain ⟨N,d,hd,hN0,hN1,hN⟩ := mixed_common_literal_arc377 m v₀ T hMax hf hV
  let P := movingPairPoly376 m v₀ i
  let F : Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ) := Matrix.of fun p k => N (p,k) ()
  have hM : affineMarks357 m v₀ 0=m := by cases m; simp [affineMarks357]
  have hF0 : atParam F 0=T := by
    ext p k
    change (N (p,k) ()).eval 0 = T p k
    have h := congrFun (congrFun hN0 (p,k)) ()
    simpa only [pCoeff,Polynomial.coeff_zero_eq_eval_zero,Matrix.of_apply] using h
  have hF1 : pCoeff 1 F=d.coeff 1 • atParam F 0 := by
    ext p k
    have h := congrFun (congrFun hN1 (p,k)) ()
    simpa only [pCoeff,F,Matrix.of_apply,Matrix.smul_apply,hF0] using h
  have hBase :
      eval (Sum.elim (literalMarkPack294 (affineMarks357 m v₀ 0))
        (fun j => (eval (Sum.elim (literalMarkPack294 (affineMarks357 m v₀ 0))
          (fun _ : J => 0)) (fanRawPolyDen307 s))⁻¹ *
          (d.eval 0)⁻¹ * (N (s (.inr j)) ()).eval 0)) q ≠ 0 := by
    have ht (j : J) : (N (s (.inr j)) ()).eval 0=T (s (.inr j)).1 (s (.inr j)).2 := by
      have h := congrFun (congrFun hN0 (s (.inr j))) ()
      simpa only [pCoeff,Polynomial.coeff_zero_eq_eval_zero,Matrix.of_apply] using h
    have hX : Sum.elim (literalMarkPack294 m)
        (fun j => (eval x (fanRawPolyDen307 s))⁻¹*T (s (.inr j)).1 (s (.inr j)).2)=x := by
      have hh := fan_raw_word_split_eval307 s x hD
      funext j
      cases j with
      | inl k => exact (congrFun hMark k).symm
      | inr k =>
        have he := congrFun hh (.inr k)
        change eval x (fanRawWord307 s (s (.inr k))) =
          eval x (fanRawPolyDen307 s) * x (.inr k) at he
        rw [congrFun hWord _] at he
        change (eval x (fanRawPolyDen307 s))⁻¹ * T (s (.inr k)).1 (s (.inr k)).2=x (.inr k)
        rw [he,← mul_assoc,inv_mul_cancel₀ hD,one_mul]
    simpa only [hM,ht,hd,inv_one,mul_one,hD₀,hX] using hx.2.1
  obtain ⟨e,he,hArc⟩ := hRankArc m v₀ N d 1 (by simp [hd]) (by simp) hR
    (by rw [hM,hD₀]; exact hD) hN hBase
  have hP0 : atParam P 0=fixedPairMatrix364 m i := by
    rw [show P=movingPairPoly376 m v₀ i from rfl,moving_pair_eval376,hM]
  have hBound (t : ℂ) (ht : e.eval t≠0) :
      (atParam P t*atParam F t).rank≤(atParam P 0*atParam F 0).rank := by
    rw [show P=movingPairPoly376 m v₀ i from rfl,moving_pair_eval376,moving_pair_eval376]
    exact hArc t ht
  have hDer := mixed_moving_pair_derivative376 P F e he _ hF1 hBound u (by rwa [hP0,hF0])
  rw [show P=movingPairPoly376 m v₀ i from rfl,moving_pair_coeff376,hP0,hF0,
    moving_pair_hessian376,hη₀] at hDer
  exact mixed_pair_range_eval378 m T i v _ hv hDer

#print axioms mixed_common_radical_generic378
end
end RectangularH3.FortyEight.SmallWide
