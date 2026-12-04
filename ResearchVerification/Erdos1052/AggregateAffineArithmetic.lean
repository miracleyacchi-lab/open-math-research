import Mathlib

namespace ResearchVerification

/-- Young's inequality in the exact form needed by aggregate source mass. -/
theorem aggregateAffineYoung (n x y : ℝ) (hn : 0 ≤ n) (hy : 0 ≤ y)
    (h : x ^ 2 ≤ 2 * n * y) : x ≤ n / 2 + y := by
  by_contra! hc
  have hp : 0 < x - (n / 2 + y) := sub_pos.mpr hc
  have hq : 0 < x + (n / 2 + y) := by linarith
  have hmul := mul_pos hp hq
  nlinarith [sq_nonneg (n / 2 - y)]

/-- An aggregate bound with a variable totient ratio and arbitrary root count. -/
theorem aggregateAffinePacket (n D κ B r s : ℝ) (hn : 0 ≤ n)
    (hk : 1 ≤ κ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hd : n ≤ κ * D) (hm : D < 7 * (1 + B) + s)
    (hs : s ^ 2 ≤ 2 * n * r * B) :
    n < 14 * κ * (1 + B) + 2 * κ ^ 2 * r * B := by
  have ht : 0 ≤ κ ^ 2 * r * B := mul_nonneg (mul_nonneg (sq_nonneg κ) hr) hB
  have hs' : (κ * s) ^ 2 ≤ 2 * n * (κ ^ 2 * r * B) := by
    calc
      (κ * s) ^ 2 = κ ^ 2 * s ^ 2 := by ring
      _ ≤ κ ^ 2 * (2 * n * r * B) := mul_le_mul_of_nonneg_left hs (sq_nonneg κ)
      _ = _ := by ring
  have hy := aggregateAffineYoung n (κ * s) (κ ^ 2 * r * B) hn ht hs'
  have hm' := mul_lt_mul_of_pos_left hm (show 0 < κ by linarith)
  nlinarith

/-- Replace the variable ratio by its squared bound 2*k+1. -/
theorem aggregateAffineRadical (n κ B r k : ℝ) (hk : 1 ≤ κ)
    (hB : 0 ≤ B) (hsq : κ ^ 2 = 2 * k + 1)
    (h : n < 14 * κ * (1 + B) + 2 * κ ^ 2 * r * B) :
    n < (14 * (1 + B) + 2 * r * B) * (2 * k + 1) := by
  have hkk : κ ≤ κ ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ κ by linarith) (show 0 ≤ κ - 1 by linarith)]
  have hmul := mul_le_mul_of_nonneg_right hkk (show 0 ≤ 14 * (1 + B) by linarith)
  calc
    n < 14 * κ * (1 + B) + 2 * κ ^ 2 * r * B := h
    _ ≤ (14 * (1 + B) + 2 * r * B) * κ ^ 2 := by nlinarith [hmul]
    _ = _ := by rw [hsq]

/-- Squared odd-prime product factors telescope over the index i. -/
theorem aggregateAffineOddFactor (i : ℝ) (hi : 1 ≤ i) :
    (2 * i + 1) ^ 2 * (2 * i - 1) ≤ (2 * i) ^ 2 * (2 * i + 1) := by
  nlinarith

/-- Once a dyadic cutoff works, every later bit interval is excluded. -/
theorem aggregateAffineDyadicStep (j C : ℕ) (hj : 1 ≤ j)
    (h : C * (2*j+1) ≤ 2^j) : C * (2*(j+1)+1) ≤ 2^(j+1) := by
  have h0 : 2*(j+1)+1 ≤ 2*(2*j+1) := by omega
  calc
    C * (2*(j+1)+1) ≤ C * (2*(2*j+1)) := Nat.mul_le_mul_left C h0
    _ = 2 * (C*(2*j+1)) := by ring
    _ ≤ 2 * 2^j := Nat.mul_le_mul_left 2 h
    _ = 2^(j+1) := by rw [pow_succ]; ring

#print axioms ResearchVerification.aggregateAffineYoung
#print axioms ResearchVerification.aggregateAffinePacket
#print axioms ResearchVerification.aggregateAffineRadical
#print axioms ResearchVerification.aggregateAffineOddFactor
#print axioms ResearchVerification.aggregateAffineDyadicStep

end ResearchVerification
