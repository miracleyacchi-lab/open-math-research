import CoreFanFullStationaryRank364
import CoreFanFullStationaryTangent365

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact RectangularH3.Projective.MotionLift
noncomputable section

private theorem stationary_restriction_jet366 {A V C : Type*}
    [Fintype A] [Fintype V] [Fintype C]
    (Q : Matrix A V ℂ) (T : Matrix V C (Polynomial ℂ)) (S : Matrix V C ℂ)
    (e : Polynomial ℂ) (he : e.eval 0≠0) (d : ℂ)
    (hT : pCoeff 1 T=d • atParam T 0 + S)
    (hMax : ∀ t, e.eval t≠0 → (Q*atParam T t).rank≤(Q*atParam T 0).rank)
    (u : C → ℂ) (hQ : (Q*atParam T 0) *ᵥ u=0) :
    Q *ᵥ (S *ᵥ u) ∈ LinearMap.range (Q*atParam T 0).mulVecLin := by
  let F := Q.map Polynomial.C*T
  have hF (t : ℂ) : atParam F t=Q*atParam T t := by
    rw [show F=Q.map Polynomial.C*T from rfl,atParam_mul,atParam_const]
  have hF1 : pCoeff 1 F=Q*pCoeff 1 T := by
    rw [show F=Q.map Polynomial.C*T from rfl,pCoeff_mul_one]
    have hq₁ : pCoeff 1 (Q.map Polynomial.C)=0 := by ext i j; simp [pCoeff]
    have hq₀ : pCoeff 0 (Q.map Polynomial.C)=Q := by rw [coeff_zero_matrix132,atParam_const]
    rw [hq₁,hq₀,Matrix.zero_mul,zero_add]
  have hh := ContactMotion340.polynomial_first_coeff_maps_relations132 F e he
    (fun t ht => by rw [hF,hF]; exact hMax t ht)
  have hu : u ∈ LinearMap.ker (atParam F 0).mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,hF]
    exact hQ
  have hc := hh hu
  rw [Submodule.mem_comap,Matrix.mulVecLin_apply,hF,hF1,hT,Matrix.mul_add,Matrix.mul_smul,
    Matrix.add_mulVec,Matrix.smul_mulVec,hQ,smul_zero,zero_add,← Matrix.mulVec_mulVec] at hc
  exact hc

set_option maxHeartbeats 1800000 in
/-- Full-support stationary shadow, on a genuine raw Gram principal open.
Every form annihilating the actual contact sum and marked radials also
annihilates the tangency complement at the selected label with a second
independent third preimage. The rank guard is independent of that direction
and of the chosen annihilating form. -/
theorem actual_full_stationary_shadow366 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (i : Fin r) :
    ∃ g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, g ≠ 0 ∧
    ∀ (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
      (u : Fin c → ℂ),
      (∀ y : Arm293 a b c r → ℂ, ((literalJacPoly294 a b c r).map (eval y)).rank≤
        Fintype.card I) →
      (∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank) →
      literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
      u ∉ Submodule.span ℂ ({m.z i} : Set (Fin c → ℂ)) →
      (fixedPairMatrix364 m i*T) *ᵥ u=0 →
      let y := literalMarkPack294 m
      let D := eval (Sum.elim y (fun _ : J => 0)) (fanRawPolyDen307 s)
      let x := Sum.elim y (fun j => D⁻¹*T (s (.inr j)).1 (s (.inr j)).2)
      D≠0 → eval x g≠0 →
      ∀ φ : Fin a × Fin b → ℂ,
        (∀ j, ∑ p : Fin a × Fin b, m.x j p.1*m.y j p.2*φ p=0) →
        (∀ j, dotProductEquiv ℂ (Fin a × Fin b) φ ∈
          (contactImage132 (literalBorderFirst365 m T j)
            (literalBorderHess365 m T j) (literalPairMatrix362 m j).mulVecLin).dualAnnihilator) →
        (fixedPairMatrix364 m i) *ᵥ φ ∈
          LinearMap.range (fixedPairMatrix364 m i*T).mulVecLin := by
  obtain ⟨g,hg,hGuard⟩ := stationary_exact_rank_guard364 s i
  refine ⟨g,hg,fun m T u hR hMax hf hu hQi => ?_⟩
  dsimp only
  intro hD hBase φ hRad hφ
  obtain ⟨v,S,hx,hy,_,hSu,hJet⟩ := actual_stationary_tangent365 m T i u hu φ hRad hφ
  let f : Matrix (Fiber293 a b c) Unit ℂ := Matrix.of fun p _ => T p.1 p.2
  let k : Matrix (Fiber293 a b c) Unit ℂ := Matrix.of fun p _ => S p.1 p.2
  have hf' : literalJac293 m*f=0 := by
    ext j v
    cases v
    exact congrFun hf j
  have hk : literalJacVelocity357 m v*f+literalJac293 m*k=0 := by
    ext j w
    cases w
    exact congrFun hJet j
  obtain ⟨N,d,hd,hN0,hN1,hN⟩ := stationary_pair_literal_arc357 m v i hx hy f k hMax hf' hk
  let U : Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ) := Matrix.of fun p k => N (p,k) ()
  let Q := fixedPairMatrix364 m i
  have hM : affineMarks357 m v 0=m := by cases m; simp [affineMarks357]
  have hU0 : atParam U 0=T := by
    ext p j
    have h := congrFun (congrFun hN0 (p,j)) ()
    change (N (p,j) ()).eval 0=T p j
    simpa only [pCoeff,Polynomial.coeff_zero_eq_eval_zero,Matrix.of_apply,f] using h
  have hU1 : pCoeff 1 U=d.coeff 1 • atParam U 0+S := by
    ext p j
    have h := congrFun (congrFun hN1 (p,j)) ()
    simpa only [pCoeff,U,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply, hU0,f,k] using h
  have hSeed : eval (Sum.elim (literalMarkPack294 (affineMarks357 m v 0))
      (fun j => (eval (Sum.elim (literalMarkPack294 (affineMarks357 m v 0))
        (fun _ : J => 0)) (fanRawPolyDen307 s))⁻¹ *
        (d.eval 0)⁻¹ * (N (s (.inr j)) ()).eval 0)) g ≠ 0 := by
    have ht (j : J) : (N (s (.inr j)) ()).eval 0=T (s (.inr j)).1 (s (.inr j)).2 := by
      have h := congrFun (congrFun hN0 (s (.inr j))) ()
      simpa only [pCoeff,Polynomial.coeff_zero_eq_eval_zero,f,Matrix.of_apply] using h
    simpa only [hM,ht,hd,inv_one,mul_one] using hBase
  obtain ⟨δ,hδ,hδrank⟩ := hGuard m v hx hy N d 1 (by simp [hd]) (by simp) hR
    (by rwa [hM]) (fun t ht => (hN t ht).2.2) hSeed
  have hQr : (Q*atParam U 0) *ᵥ u=0 := by rwa [hU0]
  have h := stationary_restriction_jet366 Q U S δ hδ _ hU1 hδrank u hQr
  rwa [hSu,hU0] at h

#print axioms actual_full_stationary_shadow366
end
end RectangularH3.FortyEight.SmallWide
