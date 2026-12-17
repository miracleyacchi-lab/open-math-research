import PaperFiniteFibre88
import PaperRationalThin80

/-! A finite choice of physical output projection does not evade the
parameter count on rational charts. No smoothness of a forgetful map
or choice of one pivot on the entire base is required. -/
namespace RectangularH3.Paper
open MvPolynomial
universe u
variable {K A B C₀ : Type u} [Field K] [Infinite K]
  [Fintype A] [Fintype B] [Fintype C₀]

theorem finite_fibre_chart_bound88
    (U : Set (A → K)) (T : C₀ → Set ((A ⊕ B) → K))
    (hU : PolynomialDense88 U)
    (hF : ∀ x ∈ U, ∃ k, PolynomialDense88 {y : B → K | Sum.elim x y ∈ T k})
    (I S : C₀ → Type u) [∀ k, Fintype (I k)] [∀ k, CommRing (S k)]
    [∀ k, Algebra K (S k)]
    (emb : ∀ k, S k →ₐ[K] FractionRing (MvPolynomial (I k) K))
    (hemb : ∀ k, Function.Injective (emb k))
    (f : ∀ k, (A ⊕ B) → S k)
    (charts : ∀ k, ∀ z ∈ T k, ∃ ev : S k →ₐ[K] K, z = ev ∘ f k) :
    ∃ k, Fintype.card A + Fintype.card B ≤ Fintype.card (I k) := by
  obtain ⟨k,hk⟩ := finite_fibre_dominant88 U T hU hF
  refine ⟨k,?_⟩
  by_contra! h
  have hc : Fintype.card (I k) < Fintype.card (A ⊕ B) := by
    simpa only [Fintype.card_sum] using h
  obtain ⟨p,hp,hz⟩ := thin_rational_chart80 (emb k) (hemb k) (f k) hc
  obtain ⟨z,hs,hn⟩ := hk p hp
  obtain ⟨ev,rfl⟩ := charts k z hs
  exact hn (by simpa only [aeval_eq_eval] using hz ev)

#print axioms finite_fibre_chart_bound88
end RectangularH3.Paper
