import CoreFanFullStationaryLiteral357
import CoreFanMotionRawExact354

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.Projective.MotionLift
noncomputable section

/-- The explicit free-coordinate inverse to the literal Gram chart. -/
theorem exact_gram_free363 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (u : Arm293 a b c r → ℂ)
    (f : Fiber293 a b c → ℂ)
    (hR : ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (hF : ((literalJacPoly294 a b c r).map (eval u)) *ᵥ f=0)
    (hD : eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 s)≠0) :
    let D := eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 s)
    let x := Sum.elim u (fun j => D⁻¹*f (s (.inr j)))
    eval x (fanRawPolyDen307 s)≠0 ∧ (fun i => eval x (fanRawWord307 s i))=f := by
  dsimp only
  let D := eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 s)
  let x := Sum.elim u (fun j => D⁻¹*f (s (.inr j)))
  obtain ⟨z,hzu,hzf⟩ := fan_raw_word_all308 s u hR hD f hF
  have hzD : eval z (fanRawPolyDen307 s)=D := by
    simp only [D,fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307,hzu]
    rfl
  have hzfree (j : J) : D * z (.inr j)=f (s (.inr j)) := by
    have hh := congrFun (fan_raw_word_split_eval307 s z (hzD.symm ▸ hD)) (.inr j)
    change eval z (fanRawWord307 s (s (.inr j))) =
      eval z (fanRawPolyDen307 s) * z (.inr j) at hh
    rw [hzD] at hh
    exact hh.symm.trans (congrFun hzf _)
  have heq : x=z := by
    funext j
    cases j with
    | inl i => exact (congrFun hzu i).symm
    | inr i =>
      change D⁻¹ * f (s (.inr i)) = z (.inr i)
      rw [← hzfree,← mul_assoc,inv_mul_cancel₀ hD,one_mul]
  change eval x (fanRawPolyDen307 s)≠0 ∧ (fun i => eval x (fanRawWord307 s i))=f
  rw [heq]
  exact ⟨hzD.symm ▸ hD,hzf⟩

set_option maxHeartbeats 900000 in
/-- Recover the exact same physical word of a moving-pair affine mark curve
in regular rational Gram coordinates. No x/y constancy is imposed here. -/
theorem affine_moving_pair_gram363 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (m v : Mark293 a b c r)
    (N : Matrix (Fiber293 a b c) Unit (Polynomial ℂ))
    (d : Polynomial ℂ) (hd : d.eval 0≠0)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hD0 : eval (Sum.elim (literalMarkPack294 (affineMarks357 m v 0))
      (fun _ : J => 0)) (fanRawPolyDen307 s) ≠ 0)
    (hJ : ∀ t, d.eval t≠0 → literalJac293 (affineMarks357 m v t) *
      ((d.eval t)⁻¹ • atParam N t)=0) :
    let u := fun t => literalMarkPack294 (affineMarks357 m v t)
    let f := fun t (i : Fiber293 a b c) => (d.eval t)⁻¹*(N i ()).eval t
    let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 s)
    let x := fun t => Sum.elim (u t) (fun j => (D t)⁻¹*f t (s (.inr j)))
    ∃ p q : Arm293 a b c r ⊕ J → Polynomial ℂ, ∃ e : Polynomial ℂ,
      e.eval 0≠0 ∧ (∀ j, (q j).eval 0≠0) ∧
      ∀ t, e.eval t≠0 → d.eval t≠0 ∧ eval (x t) (fanRawPolyDen307 s)≠0 ∧
        (∀ j, (q j).eval t*x t j=(p j).eval t) ∧
        (fun i => eval (x t) (fanRawWord307 s i))=f t := by
  dsimp only
  let u := fun t => literalMarkPack294 (affineMarks357 m v t)
  let f := fun t (i : Fiber293 a b c) => (d.eval t)⁻¹*(N i ()).eval t
  let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 s)
  let x := fun t => Sum.elim (u t) (fun j => (D t)⁻¹*f t (s (.inr j)))
  let pu : Arm293 a b c r → Polynomial ℂ :=
    fun j => markLine357 (literalMarkPack294 m j) (literalMarkPack294 v j)
  have hu (t : ℂ) (_ : d.eval t≠0) (j : Arm293 a b c r) : (1 : Polynomial ℂ).eval t*u t j=(pu j).eval t := by
    rcases j with ⟨i,j|k|l⟩ <;> simp [u,pu,affineMarks357,literalMarkPack294,markLine357] <;> ring
  have hf (t : ℂ) (ht : d.eval t≠0) (i : Fiber293 a b c) :
      d.eval t*f t i=(N i ()).eval t := by
    dsimp only [f]
    rw [← mul_assoc,mul_inv_cancel₀ ht,one_mul]
  obtain ⟨p,q,e,he,hq,hRational⟩ := raw_free_is_rational315 s u f pu (fun _ => 1)
    (fun j => N j ()) (fun _ => d) d hd (fun _ => by simp) (fun _ => hd) hu hf hD0
  refine ⟨p,q,e*d,by simp [he,hd],hq,fun t ht => ?_⟩
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  obtain ⟨hDt,hpq⟩ := hRational t ht.1
  have hKernel : ((literalJacPoly294 a b c r).map (eval (u t))) *ᵥ f t=0 := by
    rw [eval_literalJac294,show literalMarkOf294 (u t)=_ from literalMarkOf_pack294 _]
    funext i
    exact congrFun (congrFun (hJ t ht.2) i) ()
  obtain ⟨hxD,hxF⟩ := exact_gram_free363 s (u t) (f t) (hR _) hKernel hDt
  exact ⟨ht.2,hxD,hpq,hxF⟩

#print axioms exact_gram_free363
#print axioms affine_moving_pair_gram363
end
end RectangularH3.FortyEight.SmallWide
