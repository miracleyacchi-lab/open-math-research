import X1RankEnvelope0113
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RectangularH3.X1
open scoped BigOperators

def ownerCounts0113 {I J : Type*} [DecidableEq I]
    (owner : J → I) (s : Finset J) (i : I) : ℕ :=
  (s.filter (fun j => owner j = i)).card

/-- Count original, distinct labels once, including the exceptional group. -/
theorem sum_ownerCounts0113 {I J : Type*} [Fintype I] [DecidableEq I]
    (owner : J → I) (s : Finset J) :
    ∑ i : I, ownerCounts0113 owner s i = s.card := by
  simpa only [ownerCounts0113, Finset.mem_univ, Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter s Finset.univ owner

/-- X.1's envelope gives every Rado subset inequality for the selected
distinct original labels, not just the inequality for their whole union. -/
theorem actual_selected_hall_rank0113 {I J : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq J]
    (owner : J → I) (p : I → ℕ) (δ : ℕ) (f : (I → ℕ) → ℤ)
    (rank : Finset J → ℕ) (selected : Finset J)
    (hselected : selected.card ≤ δ)
    (hcap : ∀ i, ownerCounts0113 owner selected i ≤ p i)
    (hprofile : ∀ s, s ⊆ selected → (rank s : ℤ) = f (ownerCounts0113 owner s))
    (henv : ∀ x, (∀ i, x i ≤ p i) →
      min (δ : ℤ) (∑ i : I, (x i : ℤ)) ≤ f x) :
    ∀ s, s ⊆ selected → s.card ≤ rank s := by
  intro s hs
  have hsize := (Finset.card_le_card hs).trans hselected
  have hc (i : I) : ownerCounts0113 owner s i ≤ p i :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hcap i)
  have h := henv _ hc
  have hsum : (∑ i : I, (ownerCounts0113 owner s i : ℤ)) = (s.card : ℤ) := by
    exact_mod_cast sum_ownerCounts0113 owner s
  rw [hsum,min_eq_right (by exact_mod_cast hsize), ← hprofile s hs] at h
  exact_mod_cast h

end RectangularH3.X1
#print axioms RectangularH3.X1.sum_ownerCounts0113
#print axioms RectangularH3.X1.actual_selected_hall_rank0113
