import Mathlib

namespace ResearchVerification

/-- Mark-count estimate after charging all vertices with zero lattice coefficient. -/
theorem entropyPacketMarkCount (H N R J n : ℕ) (hH : 1 ≤ H)
    (hN : N ≤ R + J) (hJ : H * J ≤ n + R + 1) :
    H * N ≤ 2 * H * (R + 1) + n := by
  have hb : R + 1 ≤ H * (R + 1) := by
    simpa using Nat.mul_le_mul_right (R + 1) hH
  have hr : H * R ≤ H * (R + 1) := Nat.mul_le_mul_left H (by omega)
  calc
    H * N ≤ H * (R + J) := Nat.mul_le_mul_left H hN
    _ = H * R + H * J := by rw [Nat.mul_add]
    _ ≤ H * R + (n + R + 1) := Nat.add_le_add_left hJ _
    _ ≤ H * (R + 1) + H * (R + 1) + n := by omega
    _ = _ := by ring

/-- Five-source opposite-base norm factors are paid by their dyadic charge. -/
theorem entropyFiveChargeFactor (w : ℕ) (hw : 1 ≤ w) :
    2 ^ w + 1 ≤ 3 ^ w := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases hz : w = 0
    · subst w
      norm_num
    · have h := ih (by omega)
      simp only [pow_succ]
      omega

/-- Product form of the weighted five-source norm estimate. -/
theorem entropyFiveChargeProduct (l : List ℕ) (h : ∀ w ∈ l, 1 ≤ w) :
    (l.map (fun w => 2 ^ w + 1)).prod ≤ 3 ^ l.sum := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    have hw : 1 ≤ w := h w (by simp)
    have hws : ∀ t ∈ ws, 1 ≤ t := by
      intro t ht
      exact h t (by simp [ht])
    change (2 ^ w + 1) * (ws.map (fun t => 2 ^ t + 1)).prod ≤ 3 ^ (w + ws.sum)
    rw [pow_add]
    exact Nat.mul_le_mul (entropyFiveChargeFactor w hw) (ih hws)

theorem entropyFiveWeightNumerical : (3 : ℕ)^10 < 5^7 := by norm_num

/-- Exact rational endpoint for three-residue quotient compression. -/
theorem entropyQuotientCritical (H R B L : ℚ) (hH : 200 ≤ H)
    (hR : R ≤ H / 20) (hB : B ≤ 11 * H / 200) (hL : L ≤ 9 * B / 2)
    (hgap : H / 3 < R + L + 6) : False := by linarith

/-- Exact rational endpoint for full-source compression. -/
theorem entropyFullCritical (H R B L : ℚ) (hH : 400 ≤ H)
    (hR : R ≤ H / 10) (hB : B ≤ 41 * H / 400) (hL : L ≤ 15 * B / 4)
    (hgap : H / 2 < R + L + 6) : False := by linarith

/-- Exact rational endpoint with one source residue. -/
theorem entropyAlignedCritical (H R B L : ℚ) (hH : 250 ≤ H)
    (hR : R ≤ H / 4) (hB : B ≤ 127 * H / 500) (hL : L ≤ 17 * B / 6)
    (hgap : H < R + L + 6) : False := by linarith

/-- Exact rational endpoint for aligned primitive factors. -/
theorem entropyPrimitiveCritical (H R B L T : ℚ) (hH : 1024 ≤ H)
    (hR : R ≤ H / 4) (hB : B ≤ 257 * H / 1024) (hL : L ≤ 17 * B / 6)
    (hT : T ≤ H / 32) (hgap : H < R + L + T + 7) : False := by linarith

end ResearchVerification

#print axioms ResearchVerification.entropyPacketMarkCount
#print axioms ResearchVerification.entropyFiveChargeFactor
#print axioms ResearchVerification.entropyFiveChargeProduct
#print axioms ResearchVerification.entropyFiveWeightNumerical
#print axioms ResearchVerification.entropyQuotientCritical
#print axioms ResearchVerification.entropyFullCritical
#print axioms ResearchVerification.entropyAlignedCritical
#print axioms ResearchVerification.entropyPrimitiveCritical
