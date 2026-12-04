import Mathlib

open scoped BigOperators

namespace ResearchVerification
namespace Erdos1052

/-- A single nonnegative matrix step preserves a componentwise weighted bound. -/
theorem weightedForest_step {ι : Type*} [Fintype ι]
    (A : ι → ι → ℚ) (u v : ι → ℚ) (ρ : ℚ)
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ j, v j ≤ u j)
    (hrow : ∀ i, ∑ j, A i j * u j ≤ ρ * u i) (i : ι) :
    ∑ j, A i j * v j ≤ ρ * u i := by
  calc
    ∑ j, A i j * v j ≤ ∑ j, A i j * u j := by
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j) (hA i j))
    _ ≤ ρ * u i := hrow i

/-- Geometric domination of a sequence satisfying a one-step contraction. -/
theorem weightedForest_iterate (f : ℕ → ℚ) (ρ M : ℚ)
    (hρ : 0 ≤ ρ) (h0 : f 0 ≤ M)
    (hstep : ∀ n, f (n + 1) ≤ ρ * f n) (n : ℕ) :
    f n ≤ ρ ^ n * M := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    calc
      f (n + 1) ≤ ρ * f n := hstep n
      _ ≤ ρ * (ρ ^ n * M) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (n + 1) * M := by rw [pow_succ]; ring

/-- The geometric tail bound can be obtained by telescoping finite partial sums. -/
theorem weightedForest_sum (f : ℕ → ℚ) (ρ : ℚ)
    (hnonneg : ∀ n, 0 ≤ f n)
    (hstep : ∀ n, f (n + 1) ≤ ρ * f n) (n : ℕ) :
    (1 - ρ) * (∑ i ∈ Finset.range n, f i) ≤ f 0 := by
  have ht : ∀ m : ℕ, (1 - ρ) * (∑ i ∈ Finset.range m, f i) + f m ≤ f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      nlinarith [hstep m]
  linarith [ht n, hnonneg n]

end Erdos1052
end ResearchVerification

#print axioms ResearchVerification.Erdos1052.weightedForest_step
#print axioms ResearchVerification.Erdos1052.weightedForest_iterate
#print axioms ResearchVerification.Erdos1052.weightedForest_sum
