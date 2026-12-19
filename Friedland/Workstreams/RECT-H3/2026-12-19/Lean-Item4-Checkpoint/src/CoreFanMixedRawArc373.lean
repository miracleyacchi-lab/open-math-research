import CoreFanMixedFixedPair369
import CoreFanFullStationaryGram363

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 1200000 in
/-- The exact rank-one mixed arc returns to the original raw Gram coordinates,
and pulls any supplied nonzero-at-the-seed polynomial guard to a common
regular polynomial on that same arc. -/
theorem mixed_exact_gram_arc373 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (G : Fin a × Fin b → ℂ) (l : (Fin c → ℂ) →ₗ[ℂ] ℂ) (w : Fin r → Fin c → ℂ)
    (e : Polynomial ℂ) (he : e.eval 0≠0)
    (g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (hR : ∀ y : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval y)).rank≤Fintype.card I)
    (hReg : ∀ t, e.eval t≠0 → ∀ j, 1+t*l (w j)≠0)
    (hInc : ∀ t, e.eval t≠0 →
      literalJac293 (⟨m.x,m.y,fun j => mixedThirdMark369 l (w j) (m.z j) t⟩ :
        Mark293 a b c r) *ᵥ (fun p => (T+t • mixedRankOne369 G l) p.1 p.2)=0) :
    let y := literalMarkPack294 m
    let D₀ := eval (Sum.elim y (fun _ : J => 0)) (fanRawPolyDen307 s)
    let x₀ := Sum.elim y (fun j => D₀⁻¹*T (s (.inr j)).1 (s (.inr j)).2)
    D₀≠0 → eval x₀ g≠0 →
    ∃ (x : ℂ → Arm293 a b c r ⊕ J → ℂ) (e' : Polynomial ℂ), e'.eval 0≠0 ∧ x 0=x₀ ∧
      ∀ t, e'.eval t≠0 →
        e.eval t≠0 ∧ eval (x t) g≠0 ∧ eval (x t) (fanRawPolyDen307 s)≠0 ∧
        x t ∘ Sum.inl = literalMarkPack294
          (⟨m.x,m.y,fun j => mixedThirdMark369 l (w j) (m.z j) t⟩ : Mark293 a b c r) ∧
        (fun p => eval (x t) (fanRawWord307 s p))=
          fun p => (T+t • mixedRankOne369 G l) p.1 p.2 := by
  classical
  dsimp only
  intro hD₀ hG₀
  let S := mixedRankOne369 G l
  let mt (t : ℂ) : Mark293 a b c r :=
    ⟨m.x,m.y,fun j => mixedThirdMark369 l (w j) (m.z j) t⟩
  let u := fun t => literalMarkPack294 (mt t)
  let f := fun (t : ℂ) (j : Fiber293 a b c) => (T+t • S) j.1 j.2
  let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 s)
  let x := fun t => Sum.elim (u t) (fun j => (D t)⁻¹*f t (s (.inr j)))
  have hm0 : mt 0=m := by
    cases m
    simp [mt,mixedThirdMark369]
  have hx0 : x 0=Sum.elim (literalMarkPack294 m)
        (fun j => (eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0))
          (fanRawPolyDen307 s))⁻¹*T (s (.inr j)).1 (s (.inr j)).2) := by
    simp [x,D,u,f,hm0]
  let d (j : Fin r) : Polynomial ℂ := 1+Polynomial.X*Polynomial.C (l (w j))
  let qu : Arm293 a b c r → Polynomial ℂ := fun q => match q.2 with
    | .inl _ | .inr (.inl _) => 1
    | .inr (.inr _) => d q.1
  let pu : Arm293 a b c r → Polynomial ℂ := fun q => match q.2 with
    | .inl k => Polynomial.C (m.x q.1 k)
    | .inr (.inl k) => Polynomial.C (m.y q.1 k)
    | .inr (.inr k) => d q.1*Polynomial.C (m.z q.1 k) -
      Polynomial.X*Polynomial.C (l (m.z q.1))*Polynomial.C (w q.1 k)
  let pf : Fiber293 a b c → Polynomial ℂ := fun j =>
    Polynomial.C (T j.1 j.2)+Polynomial.X*Polynomial.C (S j.1 j.2)
  have hqu (q : Arm293 a b c r) : (qu q).eval 0≠0 := by
    rcases q with ⟨j,p|k|l'⟩ <;> simp [qu,d]
  have hU (t : ℂ) (ht : e.eval t≠0) (q : Arm293 a b c r) :
      (qu q).eval t*u t q=(pu q).eval t := by
    rcases q with ⟨j,p|k|l'⟩
    · simp [qu,pu,u,mt,literalMarkPack294]
    · simp [qu,pu,u,mt,literalMarkPack294]
    · simp only [qu,pu,u,mt,literalMarkPack294,mixedThirdMark369,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,d,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_sub,
        Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      field_simp [hReg t ht j]
  have hF (t : ℂ) (_ : e.eval t≠0) (j : Fiber293 a b c) :
      (1 : Polynomial ℂ).eval t*f t j=(pf j).eval t := by
    simp [f,pf,Matrix.smul_apply,smul_eq_mul]; ring
  obtain ⟨p,q,d₁,hd₁,hq,hRational⟩ := raw_free_is_rational315 s u f pu qu pf (fun _ => 1)
    e he hqu (fun _ => by simp) hU hF (by simpa only [u,hm0] using hD₀)
  obtain ⟨a₀,ha,hPull⟩ := rational_guard_pullback314 g x p q d₁ hd₁ hq
    (fun t ht => (hRational t ht).2) (by rwa [hx0])
  refine ⟨x,a₀*(d₁*e),by simp [ha,hd₁,he],hx0,fun t ht => ?_⟩
  rw [Polynomial.eval_mul,Polynomial.eval_mul,mul_ne_zero_iff,mul_ne_zero_iff] at ht
  obtain ⟨hDt,_⟩ := hRational t ht.2.1
  have hKernel : ((literalJacPoly294 a b c r).map (eval (u t))) *ᵥ f t=0 := by
    rw [eval_literalJac294,show literalMarkOf294 (u t)=mt t from literalMarkOf_pack294 _]
    exact hInc t ht.2.2
  obtain ⟨hxD,hxF⟩ := exact_gram_free363 s (u t) (f t) (hR _) hKernel hDt
  exact ⟨ht.2.2,hPull t ht.1,hxD,rfl,hxF⟩

#print axioms mixed_exact_gram_arc373
end
end RectangularH3.FortyEight.SmallWide
