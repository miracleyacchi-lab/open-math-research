import CoreFanMotionPackCurve324
import CoreFanRawWordAll308

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

set_option maxHeartbeats 800000 in
/-- The regular free-coordinate lift of a physical conormal curve evaluates
to the identical physical tensor, not merely some conormal with the same rank. -/
theorem physical_motion_raw_exact354 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (m : Mark293 a b c r)
    (R : Matrix (Fin c) (Fin r) (Polynomial ℂ))
    (T : Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ))
    (d e w : Polynomial ℂ) (hd : d.eval 0≠0) (he : e.eval 0≠0) (hw : w.eval 0≠0)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hD0 : eval (Sum.elim (literalMarkPack294 (physicalMarkCurve324 m R e 0))
      (fun _ : J => 0)) (fanRawPolyDen307 s) ≠ 0)
    (hJ : ∀ t, w.eval t ≠ 0 → literalJac293 (physicalMarkCurve324 m R e t) *ᵥ
      (fun p => (d.eval t)⁻¹ * (T p.1 p.2).eval t)=0) :
    let u := fun t => literalMarkPack294 (physicalMarkCurve324 m R e t)
    let f := fun t (j : Fiber293 a b c) => (d.eval t)⁻¹ * (T j.1 j.2).eval t
    let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 s)
    let x := fun t => Sum.elim (u t) (fun j => (D t)⁻¹*f t (s (.inr j)))
    ∃ p q : Arm293 a b c r ⊕ J → Polynomial ℂ, ∃ δ : Polynomial ℂ,
      δ.eval 0≠0 ∧ (∀ j, (q j).eval 0≠0) ∧
      ∀ t, δ.eval t≠0 →
        eval (x t) (fanRawPolyDen307 s)≠0 ∧
        (∀ j, (q j).eval t*x t j=(p j).eval t) ∧
        (fun i => eval (x t) (fanRawWord307 s i))=f t := by
  dsimp only
  let u := fun t => literalMarkPack294 (physicalMarkCurve324 m R e t)
  let f := fun t (j : Fiber293 a b c) => (d.eval t)⁻¹ * (T j.1 j.2).eval t
  let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 s)
  let x := fun t => Sum.elim (u t) (fun j => (D t)⁻¹*f t (s (.inr j)))
  obtain ⟨p,q,δ,hδ,hp,hδeq⟩ := physical_word_curve_rational324 m R e d w he hd T s hD0 hw
  refine ⟨p,q,δ*w,by simp [hδ,hw],hp,fun t ht => ?_⟩
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  obtain ⟨hDt,hpq⟩ := hδeq t ht.1
  have hxD : eval (x t) (fanRawPolyDen307 s)=D t := by
    simp only [D,fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307]
    rfl
  have hxd : eval (x t) (fanRawPolyDen307 s)≠0 := hxD.symm ▸ hDt
  have hf : ((literalJacPoly294 a b c r).map (eval (u t))) *ᵥ f t=0 := by
    rw [eval_literalJac294,show literalMarkOf294 (u t)=physicalMarkCurve324 m R e t from
      literalMarkOf_pack294 _]
    exact hJ t ht.2
  obtain ⟨z,hzu,hzf⟩ := fan_raw_word_all308 s (u t) (hR _) hDt (f t) hf
  have hzD : eval z (fanRawPolyDen307 s)=D t := by
    simp only [D,fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307,hzu]
    rfl
  have hzfree (j : J) : D t * z (.inr j)=f t (s (.inr j)) := by
    have hsplit := fan_raw_word_split_eval307 s z (hzD.symm ▸ hDt)
    have hh := congrFun hsplit (.inr j)
    change eval z (fanRawWord307 s (s (.inr j))) =
      eval z (fanRawPolyDen307 s) * z (.inr j) at hh
    rw [hzD] at hh
    exact hh.symm.trans (congrFun hzf _)
  have heq : x t=z := by
    funext j
    cases j with
    | inl i => exact (congrFun hzu i).symm
    | inr i =>
      change (D t)⁻¹ * f t (s (.inr i)) = z (.inr i)
      rw [← hzfree,← mul_assoc,inv_mul_cancel₀ hDt,one_mul]
  refine ⟨hxd,hpq,?_⟩
  change (fun i => eval (x t) (fanRawWord307 s i))=f t
  rw [heq]
  exact hzf

#print axioms physical_motion_raw_exact354
end
end RectangularH3.FortyEight.SmallWide
