import CoreFanUpperWordSections447

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
noncomputable section

/-- A good literal Gram point is reproduced exactly by the upper-bound
constructor applied to its evaluated conormal and its original marks. -/
theorem upper_raw_replay499 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (x : Arm293 a b c r ⊕ J → ℂ)
    (hx : eval x (fanRawPolyDen307 e)≠0) :
    let m := literalMarkOf294 (x ∘ Sum.inl)
    let T := slices293 (fun p => eval x (fanRawWord307 e p))
    upperRawPoint447 e m T=x := by
  dsimp only
  let u := x ∘ Sum.inl
  let m := literalMarkOf294 u
  let D := eval x (fanRawPolyDen307 e)
  have hpack : literalMarkPack294 m=u := by
    funext ⟨i,k⟩
    rcases k with k | (k|k) <;> rfl
  have hxD : eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 e)=D := by
    simp only [D,fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307,u]
    rfl
  change upperRawPoint447 e m _ = x
  funext q
  rcases q with q|q
  · change literalMarkPack294 m q=x (.inl q)
    rw [hpack]
    rfl
  · change (eval (Sum.elim (literalMarkPack294 m) (fun _ : J => 0))
      (fanRawPolyDen307 e))⁻¹ * eval x (fanRawWord307 e (e (.inr q))) = x (.inr q)
    have hfree := congrFun (fan_raw_word_split_eval307 e x hx) (.inr q)
    change eval x (fanRawWord307 e (e (.inr q)))=D*x (.inr q) at hfree
    rw [hpack,hxD,hfree,← mul_assoc,inv_mul_cancel₀ hx,one_mul]

#print axioms upper_raw_replay499
end
end RectangularH3.FortyEight.SmallWide
