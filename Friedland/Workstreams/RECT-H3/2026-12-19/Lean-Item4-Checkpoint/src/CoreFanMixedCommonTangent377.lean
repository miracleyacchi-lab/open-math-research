import CoreFanMixedMovingDerivative376

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 1200000 in
/-- At an original contact radical vector, vary only that label's pair and
cancel by its literal third multiplier, with zero physical conormal
derivative. This realizes the tangent used for the original-support
common radical, rather than presupposing it. -/
theorem mixed_common_tangent377 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (i : Fin r) (η : PairArm300 a b → ℂ) (hη : mixedActualRadical374 m T i η) :
    ∃ v : Mark293 a b c r, pairMotion362 v i=η ∧
      literalJacVelocity357 m v *ᵥ (fun p => T p.1 p.2)=0 := by
  classical
  let D := literalBorderFirst365 m T
  let H := literalBorderHess365 m T
  have hDz : D i η=0 := LinearMap.mem_ker.mp hη.1
  obtain ⟨α,hα⟩ := (border_radical132 (D i) (H i) η).mpr
    ⟨hDz,fun w hw => hη.2 w (LinearMap.mem_ker.mpr hw)⟩
  have he := LinearMap.mem_ker.mp hα
  change (D i η,H i η-(D i).dualMap α)=(0,0) at he
  have hH : H i η=(D i).dualMap α := sub_eq_zero.mp (congrArg Prod.snd he)
  let b₀ := (Module.evalEquiv ℂ (Fin c → ℂ)).symm α
  have hB : (D i).flip b₀=(D i).dualMap α := by
    apply LinearMap.ext
    intro w
    have h := (Module.evalEquiv ℂ (Fin c → ℂ)).apply_symm_apply α
    exact DFunLike.congr_fun h (D i w)
  let E (j : Fin r) : PairArm300 a b → ℂ := if j=i then η else 0
  let z (j : Fin r) : Fin c → ℂ := if j=i then -b₀ else 0
  let v : Mark293 a b c r := ⟨fun j k => E j (.inl k),fun j k => E j (.inr k),z⟩
  have hE (j : Fin r) : pairMotion362 v j=E j := by
    funext k
    cases k <;> rfl
  have hD_E (j : Fin r) : D j (E j)=0 := by
    by_cases hji : j=i
    · subst j
      simpa [E] using hDz
    · simp [E,hji]
  have hEq (j : Fin r) : H j (E j)+(D j).flip (z j)=0 := by
    by_cases hji : j=i
    · subst j
      simp [E,z,hH,hB]
    · simp [E,z,hji]
  refine ⟨v,by simp [hE,E],?_⟩
  have hJet := assemble_stationary_literal_jet362 m v T 0
    (fun j k => by simp) ?_ ?_
  · change literalJacVelocity357 m v *ᵥ (fun p => T p.1 p.2) +
      literalJac293 m *ᵥ (0 : Fiber293 a b c → ℂ)=0 at hJet
    rwa [Matrix.mulVec_zero,add_zero] at hJet
  · intro j
    rw [hE]
    apply (dotProductEquiv ℂ (Fin c)).injective
    have h := hD_E j
    simpa only [D,literalBorderFirst365,LinearMap.comp_apply,Matrix.mulVecLin_apply,
      LinearEquiv.coe_coe,map_zero] using h
  · intro j w
    have h := DFunLike.congr_fun (hEq j) w
    change (literalHessMatrix362 m T j *ᵥ E j) ⬝ᵥ w +
      (T.transpose *ᵥ ((literalPairMatrix362 m j) *ᵥ w)) ⬝ᵥ z j=0 at h
    have hV := Matrix.vecMul_transpose T.transpose ((literalPairMatrix362 m j) *ᵥ w)
    rw [Matrix.transpose_transpose] at hV
    rw [hE,Matrix.zero_mulVec,add_zero]
    rw [dotProduct_mulVec,hV]
    exact h

/-- Integrate a zero-physical-conormal-derivative tangent to a general
affine-mark curve. The polynomial numerator's first coefficient is only
the denominator derivative times the original conormal. -/
theorem mixed_common_literal_arc377 {a b c r : ℕ}
    (m v : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0)
    (hv : literalJacVelocity357 m v *ᵥ (fun p => T p.1 p.2)=0) :
    ∃ (N : Matrix (Fiber293 a b c) Unit (Polynomial ℂ)) (d : Polynomial ℂ),
      d.eval 0=1 ∧ pCoeff 0 N=(Matrix.of fun p _ => T p.1 p.2) ∧
      pCoeff 1 N=d.coeff 1 • (Matrix.of fun p _ => T p.1 p.2) ∧
      ∀ t, d.eval t≠0 → literalJac293 (affineMarks357 m v t) *
        ((d.eval t)⁻¹ • atParam N t)=0 := by
  classical
  let C : Matrix (Fiber293 a b c) Unit ℂ := Matrix.of fun p _ => T p.1 p.2
  let F := literalJacArc357 m v
  have h0 : affineMarks357 m v 0=m := by cases m; simp [affineMarks357]
  have hF0 : atParam F 0=literalJac293 m := by rw [show F=literalJacArc357 m v from rfl,literal_jac_arc_at357,h0]
  have hf' : (atParam F 0)*C=0 := by
    rw [hF0]
    ext p u
    cases u
    exact congrFun hf p
  have hv' : pCoeff 1 F*C+atParam F 0*(0 : Matrix (Fiber293 a b c) Unit ℂ)=0 := by
    rw [Matrix.mul_zero,add_zero,show F=literalJacArc357 m v from rfl,literal_jac_arc_velocity357]
    ext p u
    cases u
    exact congrFun hv p
  obtain ⟨N,d,hd,hN0,hN1,hExact⟩ := genuine_polynomial_incidence_arc356 F C 0
    (fun _ => True) (fun t _ => by rw [hF0,show F=literalJacArc357 m v from rfl,literal_jac_arc_at357]; exact hMax _)
    hf' hv'
  refine ⟨N,d,hd,hN0,by simpa only [add_zero] using hN1,?_⟩
  intro t ht
  rw [← literal_jac_arc_at357]
  exact hExact t trivial ht

#print axioms mixed_common_tangent377
#print axioms mixed_common_literal_arc377
end
end RectangularH3.FortyEight.SmallWide
