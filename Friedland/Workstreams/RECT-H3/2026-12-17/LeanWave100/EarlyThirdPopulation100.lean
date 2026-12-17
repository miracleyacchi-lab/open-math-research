import EarlyThirdRoundedBounds100

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Translate the balanced cyclic class populations and owner width into the
integral supply and ratio bounds used by the rounded Q chart. -/
theorem analytic_class_populations100 {a m n₁ n₂ : ℕ}
    (ha : 25 ≤ a) (hsum : n₁+n₂=a)
    (h₁ : a ≤ 2*n₁) (h₂ : 2*a ≤ 7*n₂)
    (S₁ : Fin n₁ → ℕ) (S₂ : Fin n₂ → ℕ)
    (hlo₁ : ∀ i, m ≤ S₁ i) (hlo₂ : ∀ i, m ≤ S₂ i)
    (hhi₁ : ∀ i, S₁ i ≤ m+2) (hhi₂ : ∀ i, S₂ i ≤ m+2) :
    let N₁ := ∑ i, S₁ i
    let N₂ := ∑ i, S₂ i
    8 ≤ n₁ ∧ 8 ≤ n₂ ∧ 2*a ≤ 7*n₁ ∧ 2*a ≤ 7*n₂ ∧
    a*m ≤ 2*N₁ ∧ 2*a*m ≤ 7*N₂ ∧ 2*(N₁+2*N₂) ≤ 3*a*(m+2) := by
  dsimp only
  have hlo {n : ℕ} (S : Fin n → ℕ) (h : ∀ i, m ≤ S i) : n*m ≤ ∑ i, S i := by
    calc
      _ = ∑ _i : Fin n, m := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => h i
  have hhi {n : ℕ} (S : Fin n → ℕ) (h : ∀ i, S i ≤ m+2) : (∑ i, S i) ≤ n*(m+2) := by
    calc
      _ ≤ ∑ _i : Fin n, (m+2) := Finset.sum_le_sum fun i _ => h i
      _ = _ := by simp
  refine ⟨by omega, by omega, by omega, h₂, ?_, ?_, ?_⟩
  · calc
      _ ≤ (2*n₁)*m := Nat.mul_le_mul_right _ h₁
      _ = 2*(n₁*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hlo S₁ hlo₁)
  · calc
      _ ≤ (7*n₂)*m := Nat.mul_le_mul_right _ h₂
      _ = 7*(n₂*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hlo S₂ hlo₂)
  · calc
      _ ≤ 2*(n₁*(m+2)+2*(n₂*(m+2))) := Nat.mul_le_mul_left _
        (Nat.add_le_add (hhi S₁ hhi₁) (Nat.mul_le_mul_left _ (hhi S₂ hhi₂)))
      _ = (2*(n₁+2*n₂))*(m+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

#print axioms analytic_class_populations100
end RectangularH3.EarlyTransport46
