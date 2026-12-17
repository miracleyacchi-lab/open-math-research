import PaperFractionParams80
import Mathlib.Algebra.MvPolynomial.Eval

/-! A rational chart with fewer parameters has a literal nonzero equation
that holds at every allowed specialization. The ambient specialization is
an algebra homomorphism from a chart ring, not a map from its fraction field. -/
namespace RectangularH3.Paper
open MvPolynomial
universe u
variable {K I O S : Type u} [Field K] [Fintype I] [Fintype O]
  [CommRing S] [Algebra K S]

theorem thin_rational_chart80
    (emb : S →ₐ[K] FractionRing (MvPolynomial I K)) (he : Function.Injective emb)
    (f : O → S) (h : Fintype.card I < Fintype.card O) :
    ∃ p : MvPolynomial O K, p ≠ 0 ∧
      ∀ ev : S →ₐ[K] K, aeval (ev ∘ f) p = 0 := by
  have hi := rational_param_dependent80 (emb ∘ f) h
  rw [algebraicIndependent_iff] at hi
  obtain ⟨p,hp⟩ := not_forall.mp hi
  obtain ⟨hzero,hnonzero⟩ := Classical.not_imp.mp hp
  have hz : aeval f p = 0 := by
    apply he
    rw [map_zero, MvPolynomial.comp_aeval_apply f emb p]
    exact hzero
  refine ⟨p,hnonzero,fun ev => ?_⟩
  change aeval (fun i => ev (f i)) p = 0
  rw [← MvPolynomial.comp_aeval_apply f ev p, hz, map_zero]

#print axioms thin_rational_chart80
end RectangularH3.Paper
