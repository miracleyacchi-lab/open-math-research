import SplitSlopeBridge

namespace RectangularH3.Contact
open scoped Matrix
variable {K I J T D : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype J] [Fintype T] [Fintype D] [DecidableEq D]

/-- The two G67 §4 specializations commute with taking one combined
rank witness, rather than selecting them separately per destination.
Each summand has the genuine two-slope difference form. -/
theorem split_two_scale_glue (grade : T → ℕ) (pivot : J → ℕ) (H : ℕ) (gap : D → ℕ)
    (A B : I → J → D → T → K)
    (hg : ∀ d, gap d ≠ 0)
    (htri : ∀ i j k, pivot j < grade k → (∑ r, A i j r k) = 0)
    (hb : ∀ j, pivot j ≤ H)
    (hassigned : Function.Surjective
      (show Matrix I J K from fun i j =>
        ∑ k, if grade k = pivot j then (∑ r, A i j r k) else 0).mulVec) :
    ∃ s τ : K, s ≠ 0 ∧ τ ≠ 0 ∧ (∀ r, 1 - τ ^ gap r ≠ 0) ∧
      Function.Surjective (slopeActual gap
        (fun i j r => ∑ k, A i j r k * s ^ (H - grade k))
        (fun i j r => ∑ k, B i j r k * s ^ (H - grade k)) τ).mulVec := by
  classical
  obtain ⟨s,hs,hfull⟩ := split_full_from_assigned grade pivot H
    (fun i j k => ∑ r, A i j r k) htri hb hassigned
  let X (i : I) (j : J) (r : D) := ∑ k, A i j r k * s ^ (H - grade k)
  let Y (i : I) (j : J) (r : D) := ∑ k, B i j r k * s ^ (H - grade k)
  have he : splitActual grade H (fun i j k => ∑ r, A i j r k) s =
      (show Matrix I J K from fun i j => ∑ r, X i j r) := by
    ext i j
    simp only [splitActual,X,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [he] at hfull
  obtain ⟨τ,hτ,hd,hfull'⟩ := slope_full_from_limit gap X Y hg hfull
  exact ⟨s,τ,hs,hτ,hd,hfull'⟩

#print axioms split_two_scale_glue

omit [Infinite K] in
/-- The actual slope quotient becomes the checked rational summand
after removing the common nonzero power of τ. -/
theorem split_slope_difference (τ s₀ s₁ : K) (i j : ℕ) (hτ : τ ≠ 0) (hij : i ≤ j) :
    (s₀ * τ^i - s₁ * τ^j) / (τ^i - τ^j) =
      (s₀ - s₁ * τ^(j-i)) / (1 - τ^(j-i)) := by
  have he : τ^j = τ^i * τ^(j-i) := by rw [← pow_add,Nat.add_sub_of_le hij]
  rw [he]
  have h₁ : s₀ * τ ^ i - s₁ * (τ ^ i * τ ^ (j - i)) =
      τ ^ i * (s₀ - s₁ * τ ^ (j - i)) := by ring
  have h₂ : τ ^ i - τ ^ i * τ ^ (j - i) = τ ^ i * (1 - τ ^ (j - i)) := by ring
  rw [h₁,h₂,mul_div_mul_left _ _ (pow_ne_zero _ hτ)]

#print axioms split_slope_difference
end RectangularH3.Contact
