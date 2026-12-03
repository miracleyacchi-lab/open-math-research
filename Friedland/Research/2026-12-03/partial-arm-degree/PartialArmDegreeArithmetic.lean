import Mathlib

/-! Arithmetic consequences of partial-arm degree inequalities.
Geometric hypotheses are not formalized in this file. Uncompiled candidate. -/
namespace FriedlandPartialArmDegree

theorem partial_budget (N R Rpart degree delta U : ℕ)
    (hN : R + delta = N) (hpart : N ≤ Rpart + U)
    (hdegree : Rpart + degree ≤ R) : degree + delta ≤ U := by
  omega

theorem partial_budget_three (N R Rpart kA kB kC alpha beta gamma delta U : ℕ)
    (hN : R + delta = N) (hpart : N ≤ Rpart + U)
    (hdegree : Rpart + (kA * alpha + kB * beta + kC * gamma) ≤ R) :
    kA * alpha + kB * beta + kC * gamma + delta ≤ U := by
  omega

theorem one_arm_degree (p t q alpha : ℕ)
    (ht : q ≤ t) (hdegree : alpha + t ≤ p) : alpha + q ≤ p := by
  omega

theorem positive_defect_impossible (r c t gamma : ℤ)
    (hr : c ≤ r) (hc : 0 < c) (ht : 0 < t)
    (hres : c ≤ gamma + t)
    (hbudget : (r-c)*gamma + r*t ≤ c*(r-c)) : False := by
  have h₁ := mul_le_mul_of_nonneg_left hres (sub_nonneg.mpr hr)
  have h₂ := mul_pos hc ht
  nlinarith

theorem example_coprime (delta p alpha beta gamma : ℕ)
    (h : delta + p = 6) (hd : 0 < delta)
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma)
    (hA : alpha + 2 ≤ p) (hB : beta + 2 ≤ p) (hC : gamma + 2 ≤ p)
    (hdA : 7 ∣ 40*alpha+delta) (hdB : 9 ∣ 40*beta+delta)
    (hdC : 23 ∣ 40*gamma+delta) : False := by
  obtain ⟨u, hu⟩ := hdA
  obtain ⟨v, hv⟩ := hdB
  obtain ⟨w, hw⟩ := hdC
  omega

end FriedlandPartialArmDegree
