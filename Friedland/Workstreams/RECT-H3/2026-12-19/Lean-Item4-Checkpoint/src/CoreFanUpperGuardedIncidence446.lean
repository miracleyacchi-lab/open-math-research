import CoreFanFullStationaryGram363
import CoreFanFullStationaryTangent365

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

/-- Keep any simultaneous generic guards on the original raw Gram
point while passing to the prescribed, genuinely realized conormal arc.
The lifted free parameters are rational on that identical arc. -/
theorem actual_upper_guarded_incidence446 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (m : Mark293 a b c r)
    (T D : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hArc : ∃ (v : Mark293 a b c r) (N : Matrix (Fiber293 a b c) Unit (Polynomial ℂ)) (d : Polynomial ℂ),
      (∀ i, pairMotion362 v i∈ker (literalBorderFirst365 m T i)) ∧
      d.eval 0=1 ∧ pCoeff 0 N=(Matrix.of fun p _ => T p.1 p.2) ∧
      pCoeff 1 N=d.coeff 1 • (Matrix.of fun p _ => T p.1 p.2)+(Matrix.of fun p _ => D p.1 p.2) ∧
      ∀ t, d.eval t≠0 → literalJac293 (affineMarks357 m v t) * ((d.eval t)⁻¹ • atParam N t)=0)
    (g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (hD : eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s)≠0)
    (hg : eval (Sum.elim (literalMarkPack294 m) (fun j =>
      (eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s))⁻¹*
        T (s (.inr j)).1 (s (.inr j)).2)) g≠0) :
    ∃ (v : Mark293 a b c r) (N : Matrix (Fiber293 a b c) Unit (Polynomial ℂ))
      (d E : Polynomial ℂ) (x : ℂ → Arm293 a b c r ⊕ J → ℂ)
      (p q : Arm293 a b c r ⊕ J → Polynomial ℂ),
      (∀ i, pairMotion362 v i∈ker (literalBorderFirst365 m T i)) ∧
      d.eval 0=1 ∧ E.eval 0≠0 ∧ (∀ j, (q j).eval 0≠0) ∧
      x 0=Sum.elim (literalMarkPack294 m) (fun j =>
        (eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s))⁻¹*
          T (s (.inr j)).1 (s (.inr j)).2) ∧
      pCoeff 0 N=(Matrix.of fun p _ => T p.1 p.2) ∧
      pCoeff 1 N=d.coeff 1 • (Matrix.of fun p _ => T p.1 p.2)+(Matrix.of fun p _ => D p.1 p.2) ∧
      ∀ t, E.eval t≠0 → d.eval t≠0 ∧ eval (x t) g≠0 ∧
        literalJac293 (affineMarks357 m v t) * ((d.eval t)⁻¹ • atParam N t)=0 ∧
        x t ∘ Sum.inl=literalMarkPack294 (affineMarks357 m v t) ∧
        (∀ j, (q j).eval t * x t j=(p j).eval t) ∧
        (fun i => eval (x t) (fanRawWord307 s i)) = fun i => (d.eval t)⁻¹*(N i ()).eval t := by
  classical
  obtain ⟨v,N,d,hTang,hd,hN0,hN1,hN⟩ := hArc
  have hm0 : affineMarks357 m v 0=m := by cases m; simp [affineMarks357]
  let u := fun t => literalMarkPack294 (affineMarks357 m v t)
  let f := fun t (i : Fiber293 a b c) => (d.eval t)⁻¹*(N i ()).eval t
  let D' := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 s)
  let x := fun t => Sum.elim (u t) (fun j => (D' t)⁻¹*f t (s (.inr j)))
  obtain ⟨p,q,E,hE,hq,hExact⟩ := affine_moving_pair_gram363 s m v N d (by simp [hd]) hR
    (by rwa [hm0]) hN
  have ht (i : Fiber293 a b c) : (N i ()).eval 0=T i.1 i.2 := by
    have h := congrFun (congrFun hN0 i) ()
    simpa only [pCoeff,Polynomial.coeff_zero_eq_eval_zero,Matrix.of_apply] using h
  have hx0 : x 0=Sum.elim (literalMarkPack294 m) (fun j =>
      (eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0)) (fanRawPolyDen307 s))⁻¹*
        T (s (.inr j)).1 (s (.inr j)).2) := by
    simp only [x,D',u,f,hm0,ht,hd,inv_one,one_mul]
  obtain ⟨E',hE',hguard⟩ := rational_guard_pullback314 g x p q E hE hq
    (fun t ht' => (hExact t ht').2.2.1) (by rwa [hx0])
  refine ⟨v,N,d,E*E',x,p,q,hTang,hd,by simp [hE,hE'],hq,hx0,hN0,hN1,?_⟩
  intro t ht'
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht'
  exact ⟨(hExact t ht'.1).1,hguard t ht'.2,hN t (hExact t ht'.1).1,rfl,(hExact t ht'.1).2.2.1,(hExact t ht'.1).2.2.2⟩

#print axioms actual_upper_guarded_incidence446
end
end RectangularH3.FortyEight.SmallWide
