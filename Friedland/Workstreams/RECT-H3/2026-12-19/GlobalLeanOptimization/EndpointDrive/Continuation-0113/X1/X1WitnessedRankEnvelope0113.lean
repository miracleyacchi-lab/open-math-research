import X1RankEnvelope0113
import Mathlib.Algebra.BigOperators.Ring.Finset
import X1ExchangeDifferences0113
import X1ActualRankStep0113

namespace RectangularH3.X1
open scoped BigOperators

/-- X.1 with adjacent exchange witnesses in the *same* actual finite
dimensional space. This consumer derives the concavity it needs rather
than making that a further input. -/
theorem x1_rank_envelope_of_actual_exchanges0113
    {I 𝕜 V : Type*} [Fintype I] [DecidableEq I] [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ordinary : I → Bool) (p : I → ℕ) (K δ base : ℕ) (f : (I → ℕ) → ℕ)
    (hK : ∀ i, ordinary i = true → K ≤ p i)
    (hbudget : (∑ i : I, if ordinary i then K else p i) ≤ δ)
    (hordinary : ∀ x, (∀ i, x i ≤ p i) → ∀ i,
      ordinary i = true → K ≤ x i → δ ≤ f x)
    (hexceptional : ∀ x, (∀ i, x i = 0 ∨ (ordinary i = false ∧ x i = p i)) →
      (∑ i : I, x i) ≤ f x)
    (hexchange : ∀ x, (∀ i, x i ≤ (if ordinary i then K else p i)) →
      ∀ i a, a+1 < (if ordinary i then K else p i) →
      ∃ P Q U T : Submodule 𝕜 V, P ⊔ Q = U ∧ T ≤ P ⊓ Q ∧
        Module.finrank 𝕜 P = base + f (Function.update x i (a+1)) ∧
        Module.finrank 𝕜 Q = base + f (Function.update x i (a+1)) ∧
        Module.finrank 𝕜 U = base + f (Function.update x i (a+2)) ∧
        Module.finrank 𝕜 T = base + f (Function.update x i a)) :
    ∀ x, (∀ i, x i ≤ p i) → min δ (∑ i : I, x i) ≤ f x := by
  have hen := x1_rank_envelope0113 ordinary p K (δ : ℤ)
    (fun x => (f x : ℤ)) hK ?_ ?_ ?_ ?_
  · intro x hx
    have h := hen x hx
    exact_mod_cast h
  · exact_mod_cast hbudget
  · intro x hx i hi hk
    exact_mod_cast hordinary x hx i hi hk
  · intro x hx
    exact_mod_cast hexceptional x hx
  · intro x hx i a b hab hb
    refine antitone_difference_of_exchange0113 (fun k => (f (Function.update x i k) : ℤ))
      (if ordinary i then K else p i) ?_ a b hab hb
    intro k hk
    obtain ⟨P,Q,U,T,hU,hT,hp,hq,hu,ht⟩ := hexchange x hx i k hk
    exact swap_midpoint_of_submodule_witness0113 P Q U T _ _ _ _ hU hT hp hq hu ht

end RectangularH3.X1
#print axioms RectangularH3.X1.x1_rank_envelope_of_actual_exchanges0113
