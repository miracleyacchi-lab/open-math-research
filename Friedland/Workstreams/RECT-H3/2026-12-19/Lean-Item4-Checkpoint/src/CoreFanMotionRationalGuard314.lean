import CoreFanMotionJointRank306

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix LinearMap Module RectangularH3.Contact
noncomputable section

/-- Any rational coordinate curve regular at zero preserves an exact
polynomial-open guard nonvanishing at its base. -/
theorem rational_guard_pullback314 {σ : Type*}
    (g : MvPolynomial σ ℂ) (u : ℂ → σ → ℂ)
    (p q : σ → Polynomial ℂ) (d : Polynomial ℂ) (hd : d.eval 0≠0)
    (h0 : ∀ i, (q i).eval 0≠0)
    (hq : ∀ t, d.eval t≠0 → ∀ i, (q i).eval t * u t i = (p i).eval t)
    (hg : eval (u 0) g≠0) :
    ∃ e : Polynomial ℂ, e.eval 0≠0 ∧ ∀ t, e.eval t≠0 → eval (u t) g≠0 := by
  have hn (f : MvPolynomial σ ℂ) :
      ∃ P Q : Polynomial ℂ, Q.eval 0≠0 ∧
        ∀ t, d.eval t≠0 → P.eval t = Q.eval t * eval (u t) f := by
    induction f using MvPolynomial.induction_on with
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
  obtain ⟨P,Q,hQ,h⟩ := hn g
  refine ⟨d*P,by rw [Polynomial.eval_mul,h 0 hd]; exact mul_ne_zero hd (mul_ne_zero hQ hg),fun t ht hz => ?_⟩
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  exact ht.2 (by rw [h t ht.1,hz,mul_zero])

theorem fan_joint_rank_on_rational_arc314 {I J L σ : Type*}
    [Fintype I] [Fintype J] [Fintype L]
    (A : Matrix I J (MvPolynomial σ ℂ)) (B : Matrix L J (MvPolynomial σ ℂ)) :
    ∃ g : MvPolynomial σ ℂ, g ≠ 0 ∧
      ∀ (u : ℂ → σ → ℂ) (p q : σ → Polynomial ℂ) (d : Polynomial ℂ),
        d.eval 0≠0 → (∀ i, (q i).eval 0≠0) →
        (∀ t, d.eval t≠0 → ∀ i, (q i).eval t * u t i=(p i).eval t) →
        eval (u 0) g ≠ 0 →
        ∃ e : Polynomial ℂ, e.eval 0 ≠ 0 ∧
          ∀ t : ℂ, e.eval t ≠ 0 →
            (A.map (eval (u t))).rank = (A.map (eval (u 0))).rank ∧
              finrank ℂ ((ker (A.map (eval (u t))).mulVecLin).map
                (B.map (eval (u t))).mulVecLin) =
              finrank ℂ ((ker (A.map (eval (u 0))).mulVecLin).map
                (B.map (eval (u 0))).mulVecLin) := by
  obtain ⟨n,m,_,_,g,hg,hgopen⟩ := fan_border_and_projected_rank_open306 A B
  refine ⟨g,hg,fun u p q d hd hq hu hgu => ?_⟩
  obtain ⟨e,he,h⟩ := rational_guard_pullback314 g u p q d hd hq hu hgu
  refine ⟨e,he,fun t ht => ?_⟩
  have h₀ := hgopen (u 0) hgu
  have ht' := hgopen (u t) (h t ht)
  exact ⟨ht'.1.trans h₀.1.symm,ht'.2.trans h₀.2.symm⟩

#print axioms fan_joint_rank_on_rational_arc314
#print axioms rational_guard_pullback314
end
end RectangularH3.FortyEight.SmallWide
