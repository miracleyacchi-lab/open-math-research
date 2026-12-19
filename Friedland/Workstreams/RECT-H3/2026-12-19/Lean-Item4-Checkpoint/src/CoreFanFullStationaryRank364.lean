import CoreFanFullStationaryGram363
import CoreFanFullStationaryRestriction358

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

def stationaryProjectionPoly364 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (i : Fin r) :
    Matrix (PairArm300 a b) (Fin c) (MvPolynomial (Arm293 a b c r ⊕ J) ℂ) :=
  ((pairPoly300 i).map (rename Sum.inl)).transpose *
    Matrix.of (fun p k => fanRawWord307 s (p,k))

def fixedPairMatrix364 {a b c r : ℕ} (m : Mark293 a b c r) (i : Fin r) :
    Matrix (PairArm300 a b) (Fin a × Fin b) ℂ :=
  ((pairPoly300 i).map (eval (literalMarkPack294 m))).transpose

set_option maxHeartbeats 1300000 in
/-- The maximum-rank polynomial on the raw Gram chart controls the rank of
the actual fixed-i restriction throughout the same stationary physical arc.
No maximality of a separately selected intersection curve is assumed. -/
theorem stationary_exact_rank_guard364 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (i : Fin r) :
    ∃ g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, g ≠ 0 ∧
      ∀ (m v : Mark293 a b c r) (_hx : v.x i=0) (_hy : v.y i=0)
        (N : Matrix (Fiber293 a b c) Unit (Polynomial ℂ)) (d e : Polynomial ℂ)
        (_hd : d.eval 0≠0) (_he : e.eval 0≠0)
        (_hR : ∀ u : Arm293 a b c r → ℂ,
          ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
        (_hD0 : eval (Sum.elim (literalMarkPack294 (affineMarks357 m v 0))
          (fun _ : J => 0)) (fanRawPolyDen307 s) ≠ 0)
        (_hJ : ∀ t, d.eval t≠0 → literalJac293 (affineMarks357 m v t) *
          ((d.eval t)⁻¹ • atParam N t)=0),
        let Q := fixedPairMatrix364 m i
        let T : Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ) :=
           Matrix.of fun p k => N (p,k) ()
        let u := literalMarkPack294 (affineMarks357 m v 0)
        let D := eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 s)
        let x := Sum.elim u (fun j => D⁻¹*(d.eval 0)⁻¹*(N (s (.inr j)) ()).eval 0)
        eval x g ≠ 0 →
        ∃ δ : Polynomial ℂ, δ.eval 0≠0 ∧
          ∀ t, δ.eval t≠0 → (Q*atParam T t).rank≤(Q*atParam T 0).rank := by
  let A := stationaryProjectionPoly364 s i
  obtain ⟨n,hUpper,g,hg,hOpen⟩ := fan_global_rank_open306 A
  refine ⟨g,hg,fun m v hx hy N d e hd he hR hD0 hJ => ?_⟩
  dsimp only
  intro hSeed
  let u := fun t => literalMarkPack294 (affineMarks357 m v t)
  let f := fun t (j : Fiber293 a b c) => (d.eval t)⁻¹ * (N j ()).eval t
  let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 s)
  let x := fun t => Sum.elim (u t) (fun j => (D t)⁻¹*f t (s (.inr j)))
  let Q := fixedPairMatrix364 m i
  let T : Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ) :=
    Matrix.of fun p k => N (p,k) ()
  have hSeed' : eval (x 0) g≠0 := by simpa only [x,u,f,D,mul_assoc] using hSeed
  obtain ⟨_,_,δ,hδ,_,hδeq⟩ := affine_moving_pair_gram363 s m v N d hd hR hD0 hJ
  have hEval (t : ℂ) (ht : δ.eval t≠0) :
      (A.map (eval (x t))).rank = (Q*atParam T t).rank := by
    obtain ⟨hdt,_,_,hf⟩ := hδeq t ht
    have hQ : (((pairPoly300 i).map (rename Sum.inl)).transpose).map (eval (x t))=Q := by
      ext j p
      have hx' (k : Fin a) := congrFun hx k
      have hy' (k : Fin b) := congrFun hy k
      cases j <;>
        simp only [Q,fixedPairMatrix364,pairPoly300,Matrix.map_apply,Matrix.transpose_apply,
          Matrix.of_apply,eval_rename] <;>
        split_ifs <;>
        simp [x,u,literalMarkPack294,affineMarks357,hx',hy']
    have hT : (Matrix.of (fun p k => fanRawWord307 s (p,k))).map (eval (x t))=
        (d.eval t)⁻¹ • atParam T t := by
      ext p k
      exact congrFun hf (p,k)
    rw [show A=stationaryProjectionPoly364 s i from rfl,stationaryProjectionPoly364,
      Matrix.map_mul,hQ,hT,Matrix.mul_smul]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors _
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hdt)).mem_nonZeroDivisors
  refine ⟨δ*e,by simp [hδ,he],fun t ht => ?_⟩
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  change (Q*atParam T t).rank≤(Q*atParam T 0).rank
  rw [← hEval t ht.1,← hEval 0 hδ,hOpen _ hSeed']
  exact hUpper _

#print axioms stationary_exact_rank_guard364
end
end RectangularH3.FortyEight.SmallWide
