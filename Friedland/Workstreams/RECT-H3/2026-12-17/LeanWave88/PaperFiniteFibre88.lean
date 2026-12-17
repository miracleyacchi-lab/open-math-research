import PaperFibreSpecialize88

/-! A dense base and jointly covering fibre charts yield one dominant
joint chart. The selected chart need not be constant on the base. -/
namespace RectangularH3.Paper
open MvPolynomial
open scoped BigOperators
variable {K A B C₀ : Type*} [Field K] [Infinite K] [Fintype C₀]

theorem finite_fibre_dominant88 (U : Set (A → K))
    (T : C₀ → Set ((A ⊕ B) → K))
    (hU : PolynomialDense88 U)
    (hF : ∀ x ∈ U, ∃ k, PolynomialDense88 {y : B → K | Sum.elim x y ∈ T k}) :
    ∃ k, PolynomialDense88 (T k) := by
  classical
  by_contra! h
  have obs (k : C₀) : ∃ f : MvPolynomial (A ⊕ B) K, f ≠ 0 ∧ ∀ z ∈ T k, eval z f = 0 := by
    have hn := h k
    unfold PolynomialDense88 at hn
    push Not at hn
    exact hn
  choose p hp hvanish using obs
  have witnesses (k : C₀) : ∃ z : (A ⊕ B) → K, eval z (p k) ≠ 0 := by
    by_contra! hn
    apply hp k
    apply MvPolynomial.funext
    intro x
    simpa using hn x
  choose z hz using witnesses
  let s (k : C₀) := specRight88 (p k) (fun i => z k (Sum.inr i))
  have hs (k : C₀) : s k ≠ 0 := by
    intro he
    apply hz k
    have hh := eval_specRight88 (p k) (fun i => z k (Sum.inl i)) (fun i => z k (Sum.inr i))
    change eval (fun i => z k (Sum.inl i)) (s k) = _ at hh
    rw [he,map_zero] at hh
    have hfun : Sum.elim (fun i => z k (Sum.inl i)) (fun i => z k (Sum.inr i)) = z k := by
      funext i
      cases i <;> rfl
    rw [hfun] at hh
    exact hh.symm
  obtain ⟨x,hx,hxprod⟩ := hU (∏ k, s k) (Finset.prod_ne_zero_iff.mpr (fun k _ => hs k))
  obtain ⟨k,hk⟩ := hF x hx
  have hxs : eval x (s k) ≠ 0 := by
    rw [map_prod] at hxprod
    exact (Finset.prod_ne_zero_iff.mp hxprod) k (Finset.mem_univ _)
  have hleft : specLeft88 (p k) x ≠ 0 := by
    intro hn
    apply hxs
    change eval x (specRight88 (p k) (fun i => z k (Sum.inr i))) = 0
    rw [eval_specRight88,←eval_specLeft88,hn,map_zero]
  obtain ⟨y,hy,hn⟩ := hk _ hleft
  rw [eval_specLeft88,hvanish k _ hy] at hn
  exact hn rfl

#print axioms finite_fibre_dominant88
end RectangularH3.Paper
