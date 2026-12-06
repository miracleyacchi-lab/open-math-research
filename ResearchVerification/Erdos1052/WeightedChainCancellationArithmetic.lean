import Mathlib

namespace ResearchVerification.Erdos1052

/-- Largest exponent in a finite list, with zero on the empty list. -/
def wcMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (wcMax xs)

/-- Sum of the pairwise minimum exponents, over unordered distinct positions. -/
def wcPairs : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.map (fun y => min x y)).sum + wcPairs xs

theorem wc_min_max_le_sum (a : ℕ) (xs : List ℕ) :
    min a (wcMax xs) ≤ (xs.map (fun b => min a b)).sum := by
  induction xs with
  | nil => simp [wcMax]
  | cons b xs ih =>
    simp only [wcMax, List.map_cons, List.sum_cons]
    by_cases hb : b ≤ wcMax xs
    · rw [max_eq_right hb]
      omega
    · have hb' : wcMax xs ≤ b := by omega
      rw [max_eq_left hb']
      omega

theorem wc_sum_le_max_add_pairs (xs : List ℕ) :
    xs.sum ≤ wcMax xs + wcPairs xs := by
  induction xs with
  | nil => simp [wcMax, wcPairs]
  | cons a xs ih =>
    simp only [List.sum_cons, wcMax, wcPairs]
    have h := wc_min_max_le_sum a xs
    have hm : a + wcMax xs = max a (wcMax xs) + min a (wcMax xs) := by
      by_cases ha : a ≤ wcMax xs
      · rw [max_eq_right ha, min_eq_left ha]
        omega
      · have ha' : wcMax xs ≤ a := by omega
        rw [max_eq_left ha', min_eq_right ha']
        omega
    omega

theorem wc_max_le_of_forall (xs : List ℕ) (E : ℕ)
    (h : ∀ a ∈ xs, a ≤ E) : wcMax xs ≤ E := by
  induction xs with
  | nil => simp [wcMax]
  | cons a xs ih =>
    have ha : a ≤ E := h a (by simp)
    have ht : ∀ b ∈ xs, b ≤ E := by
      intro b hb
      exact h b (by simp [hb])
    have hx := ih ht
    simp only [wcMax]
    exact max_le ha hx

/-- The valuation inequality underlying the product-of-gcds bound. -/
theorem wc_valuation_budget (xs : List ℕ) (E : ℕ)
    (h : ∀ a ∈ xs, a ≤ E) : xs.sum ≤ E + wcPairs xs := by
  have hm := wc_max_le_of_forall xs E h
  have hs := wc_sum_le_max_add_pairs xs
  omega

/-- An edge of a chain of 2h vertices is crossed by at most h² pairs. -/
theorem wc_edge_crossings (h j : ℤ) : j * (2*h-j) ≤ h^2 := by
  nlinarith [sq_nonneg (h-j)]

#print axioms wc_min_max_le_sum
#print axioms wc_sum_le_max_add_pairs
#print axioms wc_max_le_of_forall
#print axioms wc_valuation_budget
#print axioms wc_edge_crossings

end ResearchVerification.Erdos1052
