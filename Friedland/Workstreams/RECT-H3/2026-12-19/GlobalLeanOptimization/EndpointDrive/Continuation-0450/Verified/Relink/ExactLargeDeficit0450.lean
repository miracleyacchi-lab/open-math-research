import SmallDeficitExactE0258
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107

/-- Exact c-budget, not a cutoff chosen by enumeration. In the other eleven
    leaves c must satisfy this bound whenever E exceeds 3b. -/
theorem large_deficit_c_budget_iff0450 {a b c : ℕ} (hs : Strict a b c) :
    3*b < deficit a b c ↔ c ≤ a*b*L a b/(3*b+1)-L a b := by
  have hc : 0<c := by have := hs.ordered₂; omega
  have hD : 0<L a b+c := by omega
  have hb : 0<3*b+1 := by omega
  rw [deficit_eq_floor0258 hs]
  constructor
  · intro h
    have h₁ : (3*b+1)*(L a b+c)≤a*b*L a b :=
      (Nat.le_div_iff_mul_le hD).mp (by omega)
    have h₂ : L a b+c≤a*b*L a b/(3*b+1) :=
      (Nat.le_div_iff_mul_le hb).mpr (by rwa [Nat.mul_comm])
    omega
  · intro h
    have h₁ : L a b+c≤a*b*L a b/(3*b+1) := by omega
    have h₂ := (Nat.le_div_iff_mul_le hb).mp h₁
    have h₃ : 3*b+1≤a*b*L a b/(L a b+c) :=
      (Nat.le_div_iff_mul_le hD).mpr (by rwa [Nat.mul_comm])
    omega

theorem large_deficit_rank_budget_iff0450 {a b c : ℕ} (hs : Strict a b c) :
    3*b < deficit a b c ↔ expected a b c < (a-3)*b := by
  have hA : a*b=(a-3)*b+3*b := by
    rw [←Nat.add_mul]
    congr 1
    have := hs.first
    omega
  have hR := (strict_rank_range0143 hs).2
  unfold deficit
  omega

#print axioms large_deficit_c_budget_iff0450
#print axioms large_deficit_rank_budget_iff0450
end RectangularH3.Backwards107
