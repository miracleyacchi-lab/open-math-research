import X1BoxEndpoint0113
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RectangularH3.X1

open scoped BigOperators

private theorem sum_update_cast0113 {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℕ) (i : I) (a : ℕ) :
    (∑ j : I, (Function.update x i a j : ℤ)) =
      (∑ j ∈ (Finset.univ.erase i), (x j : ℤ)) + (a : ℤ) := by
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · simp

/-- The count-profile part of V24 X.1. A single witnessed rank profile f
is shared by all count choices; f can come from dimensions of actual sums
once the orbit and rank-minor hypotheses are supplied. -/
theorem x1_rank_envelope0113 {I : Type*} [Fintype I] [DecidableEq I]
    (ordinary : I → Bool) (p : I → ℕ) (K : ℕ) (δ : ℤ) (f : (I → ℕ) → ℤ)
    (hK : ∀ i, ordinary i = true → K ≤ p i)
    (hbudget : (∑ i : I, ((if ordinary i then K else p i : ℕ) : ℤ)) ≤ δ)
    (hordinary : ∀ x, (∀ i, x i ≤ p i) → ∀ i,
      ordinary i = true → K ≤ x i → δ ≤ f x)
    (hexceptional : ∀ x, (∀ i, x i = 0 ∨ (ordinary i = false ∧ x i = p i)) →
      (∑ i : I, (x i : ℤ)) ≤ f x)
    (hconc : ∀ x, (∀ i, x i ≤ (if ordinary i then K else p i)) →
      ∀ i a b, a ≤ b → b < (if ordinary i then K else p i) →
      f (Function.update x i (b+1)) - f (Function.update x i b) ≤
        f (Function.update x i (a+1)) - f (Function.update x i a)) :
    ∀ x, (∀ i, x i ≤ p i) → min δ (∑ i : I, (x i : ℤ)) ≤ f x := by
  intro x hx
  by_cases ex : ∃ i, ordinary i = true ∧ K ≤ x i
  · obtain ⟨i,hi,hiK⟩ := ex
    exact (min_le_left _ _).trans (hordinary x hx i hi hiK)
  let cap : I → ℕ := fun i => if ordinary i then K else p i
  have hcap : ∀ i, x i ≤ cap i := by
    intro i
    by_cases hi : ordinary i = true
    · simp only [cap,hi,if_true]
      have hn : ¬ K ≤ x i := fun h => ex ⟨i,hi,h⟩
      omega
    · simp [cap,hi,hx i]
  have H := box_nonnegative_of_witnessed_concavity0113 cap
    (fun y => f y - ∑ i : I, (y i : ℤ)) ?_ ?_ x hcap
  · exact (min_le_right _ _).trans (Int.sub_nonneg.mp H)
  · intro y hy i a b hab hb
    simp only [sum_update_cast0113, Nat.cast_add, Nat.cast_one]
    have h := hconc y hy i a b hab hb
    omega
  · intro y hy
    apply Int.sub_nonneg.mpr
    by_cases ey : ∃ i, ordinary i = true ∧ K ≤ y i
    · obtain ⟨i,hi,hiK⟩ := ey
      have hycap (j : I) : y j ≤ cap j := (hy j).elim (fun h => by simp [h]) (fun h => h.le)
      have hyp (j : I) : y j ≤ p j := by
        by_cases hj : ordinary j = true
        · exact (by simpa [cap,hj] using hycap j : y j ≤ K).trans (hK j hj)
        · simpa [cap,hj] using hycap j
      have hsum : (∑ j : I, (y j : ℤ)) ≤ (∑ j : I, (cap j : ℤ)) := by
        exact Finset.sum_le_sum (fun j _ => by exact_mod_cast hycap j)
      exact (hsum.trans hbudget).trans (hordinary y hyp i hi hiK)
    · apply hexceptional
      intro i
      rcases hy i with h | h
      · exact Or.inl h
      · cases hi : ordinary i with
        | false => exact Or.inr ⟨rfl, by simpa [cap,hi] using h⟩
        | true =>
          exact False.elim (ey ⟨i,hi,by simpa [cap,hi] using h.ge⟩)

end RectangularH3.X1
#print axioms RectangularH3.X1.x1_rank_envelope0113
