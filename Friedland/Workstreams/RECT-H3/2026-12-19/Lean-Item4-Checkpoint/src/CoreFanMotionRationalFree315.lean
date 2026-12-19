import CoreFanMotionRationalGuard314
import CoreFanRawWord307

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix LinearMap Module RectangularH3.Contact
noncomputable section

theorem rational_polynomial_eval315 {σ : Type*}
    (g : MvPolynomial σ ℂ) (u : ℂ → σ → ℂ)
    (p q : σ → Polynomial ℂ) (d : Polynomial ℂ) (h0 : ∀ i, (q i).eval 0≠0)
    (hq : ∀ t, d.eval t≠0 → ∀ i, (q i).eval t * u t i = (p i).eval t) :
    ∃ P Q : Polynomial ℂ, Q.eval 0≠0 ∧
      ∀ t, d.eval t≠0 → P.eval t=Q.eval t * eval (u t) g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Polynomial.C a,1,by simp,fun t _ => by simp⟩
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨P₁,Q₁,h₁,e₁⟩ := ih₁
    obtain ⟨P₂,Q₂,h₂,e₂⟩ := ih₂
    refine ⟨P₁*Q₂+Q₁*P₂,Q₁*Q₂,by simp [h₁,h₂],fun t ht => ?_⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,map_add,e₁ t ht,e₂ t ht]
    ring
  | mul_X f i ih =>
    obtain ⟨P,Q,h,e⟩ := ih
    refine ⟨P*p i,Q*q i,by simp [h,h0],fun t ht => ?_⟩
    simp only [Polynomial.eval_mul,map_mul,eval_X,e t ht]
    rw [← hq t ht i]
    ring

/-- Recovering free Gram coordinates from a rational physical word
preserves rationality and regular denominators at the very same seed. -/
theorem raw_free_is_rational315 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c)
    (u : ℂ → Arm293 a b c r → ℂ) (f : ℂ → Fiber293 a b c → ℂ)
    (pu qu : Arm293 a b c r → Polynomial ℂ) (pf qf : Fiber293 a b c → Polynomial ℂ)
    (d : Polynomial ℂ) (hd : d.eval 0≠0)
    (hu0 : ∀ i, (qu i).eval 0≠0) (hf0 : ∀ j, (qf j).eval 0≠0)
    (hu : ∀ t, d.eval t≠0 → ∀ i, (qu i).eval t * u t i = (pu i).eval t)
    (hf : ∀ t, d.eval t≠0 → ∀ j, (qf j).eval t * f t j = (pf j).eval t)
    (hD0 : eval (Sum.elim (u 0) (fun _ : J => 0)) (fanRawPolyDen307 e) ≠ 0) :
    let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 e)
    let x := fun t => Sum.elim (u t) (fun j => (D t)⁻¹ * f t (e (.inr j)))
    ∃ p q : Arm293 a b c r ⊕ J → Polynomial ℂ, ∃ δ : Polynomial ℂ,
      δ.eval 0≠0 ∧ (∀ j, (q j).eval 0≠0) ∧
      ∀ t, δ.eval t≠0 → D t≠0 ∧ ∀ j, (q j).eval t * x t j=(p j).eval t := by
  dsimp only
  let D := fun t => eval (Sum.elim (u t) (fun _ : J => 0)) (fanRawPolyDen307 e)
  obtain ⟨P,Q,hQ,hPQ⟩ := rational_polynomial_eval315 (fanRawPolyDen307 e)
    (fun t => Sum.elim (u t) (fun _ : J => 0))
    (Sum.elim pu (fun _ => 0)) (Sum.elim qu (fun _ => 1)) d
    (fun j => by cases j with | inl i => exact hu0 i | inr i => simp)
    (fun t ht j => by cases j with | inl i => exact hu t ht i | inr i => simp)
  have hP : P.eval 0≠0 := by rw [hPQ 0 hd]; exact mul_ne_zero hQ hD0
  refine ⟨Sum.elim pu (fun j => Q * pf (e (.inr j))),
    Sum.elim qu (fun j => P * qf (e (.inr j))),d*P,
    by simp [hd,hP],fun j => ?_,fun t ht => ?_⟩
  · cases j with
    | inl i => exact hu0 i
    | inr i => simp [hP,hf0]
  · rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    have hDt : D t≠0 := by
      intro hz
      have hh : P.eval t=Q.eval t*D t := hPQ t ht.1
      exact ht.2 (by rw [hh,hz,mul_zero])
    refine ⟨hDt,fun j => ?_⟩
    cases j with
    | inl i => exact hu t ht.1 i
    | inr i =>
      change ((P * qf (e (.inr i))).eval t)*((D t)⁻¹ * f t (e (.inr i))) = (Q * pf (e (.inr i))).eval t
      have hp : P.eval t=Q.eval t*D t := hPQ t ht.1
      simp only [Polynomial.eval_mul]
      rw [hp,show Q.eval t * D t * (qf (e (.inr i))).eval t *
          ((D t)⁻¹ * f t (e (.inr i))) =
          (Q.eval t * ((qf (e (.inr i))).eval t * f t (e (.inr i)))) *
            (D t*(D t)⁻¹) by ring,
          mul_inv_cancel₀ hDt,mul_one,hf t ht.1]

#print axioms raw_free_is_rational315
end
end RectangularH3.FortyEight.SmallWide
