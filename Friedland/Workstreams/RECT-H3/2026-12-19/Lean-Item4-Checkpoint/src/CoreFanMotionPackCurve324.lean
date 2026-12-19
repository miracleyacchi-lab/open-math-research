import CoreFanMotionRationalFree315
import CoreFanLiteralRankOpen294

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

/-- Actual marked curve coordinates for the normalized/lifted fixed-pair
arc: x,y are fixed, the third marks are R/e, the full tensor is T/d. -/
def physicalMarkCurve324 {a b c r : ℕ} (m : Mark293 a b c r)
    (R : Matrix (Fin c) (Fin r) (Polynomial ℂ)) (e : Polynomial ℂ)
    (t : ℂ) : Mark293 a b c r :=
  ⟨m.x,m.y,fun i k => (e.eval t)⁻¹ * (R k i).eval t⟩

theorem physical_mark_curve_rational324 {a b c r : ℕ} (m : Mark293 a b c r)
    (R : Matrix (Fin c) (Fin r) (Polynomial ℂ)) (e : Polynomial ℂ)
    (he : e.eval 0≠0) :
    ∃ p q : Arm293 a b c r → Polynomial ℂ,
      (∀ j, (q j).eval 0≠0) ∧ ∀ t, e.eval t≠0 → ∀ j,
        (q j).eval t*(literalMarkPack294 (physicalMarkCurve324 m R e t)) j=(p j).eval t := by
  let p : Arm293 a b c r → Polynomial ℂ := fun j => match j.2 with
    | .inl i => Polynomial.C (m.x j.1 i)
    | .inr (.inl k) => Polynomial.C (m.y j.1 k)
    | .inr (.inr l) => R l j.1
  let q : Arm293 a b c r → Polynomial ℂ := fun j => match j.2 with
    | .inl _ | .inr (.inl _) => 1
    | .inr (.inr _) => e
  refine ⟨p,q,?_,fun t ht j => ?_⟩
  · rintro ⟨i,j|k|l⟩ <;> simp [q,he]
  · rcases j with ⟨i,j|k|l⟩ <;>
      simp [p,q,literalMarkPack294,physicalMarkCurve324,← mul_assoc,mul_inv_cancel₀ ht]

set_option maxHeartbeats 1200000 in
theorem physical_word_curve_rational324 {a b c r : ℕ} (m : Mark293 a b c r)
    (R : Matrix (Fin c) (Fin r) (Polynomial ℂ)) (e d w : Polynomial ℂ)
    (he : e.eval 0≠0) (hd : d.eval 0≠0)
    (T : Matrix (Fin a × Fin b) (Fin c) (Polynomial ℂ))
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c)
    (hD0 : eval (Sum.elim (literalMarkPack294 (physicalMarkCurve324 m R e 0))
      (fun _ : J => 0)) (fanRawPolyDen307 s)≠0)
    (hw : w.eval 0≠0) :
    let u := fun t => literalMarkPack294 (physicalMarkCurve324 m R e t)
    let f := fun t (j : Fiber293 a b c) => (d.eval t)⁻¹ * (T j.1 j.2).eval t
    let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 s)
    let x := fun t => Sum.elim (u t) (fun j => (D t)⁻¹ * f t (s (.inr j)))
    ∃ p q : Arm293 a b c r ⊕ J → Polynomial ℂ, ∃ δ : Polynomial ℂ,
      δ.eval 0≠0 ∧ (∀ j, (q j).eval 0≠0) ∧
      ∀ t, δ.eval t≠0 → D t≠0 ∧ ∀ j, (q j).eval t*x t j=(p j).eval t := by
  dsimp only
  let u := fun t => literalMarkPack294 (physicalMarkCurve324 m R e t)
  let f := fun t (j : Fiber293 a b c) => (d.eval t)⁻¹ * (T j.1 j.2).eval t
  obtain ⟨p,q,hq,h⟩ := physical_mark_curve_rational324 m R e he
  have hu (t : ℂ) (ht : (w*e*d).eval t≠0) (j : Arm293 a b c r) :
      (q j).eval t*u t j=(p j).eval t := by
    rw [Polynomial.eval_mul,Polynomial.eval_mul,mul_ne_zero_iff,mul_ne_zero_iff] at ht
    exact h t ht.1.2 j
  have hf (t : ℂ) (ht : (w*e*d).eval t≠0) (j : Fiber293 a b c) :
      d.eval t*f t j=(T j.1 j.2).eval t := by
    rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    change d.eval t * ((d.eval t)⁻¹ * (T j.1 j.2).eval t) = _
    rw [← mul_assoc,mul_inv_cancel₀ ht.2,one_mul]
  exact raw_free_is_rational315 s u f p q (fun j => T j.1 j.2) (fun _ => d) (w*e*d)
    (by simp [hw,he,hd]) hq (fun _ => hd) hu hf hD0

#print axioms physical_word_curve_rational324
end
end RectangularH3.FortyEight.SmallWide
