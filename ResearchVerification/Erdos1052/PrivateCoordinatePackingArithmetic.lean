import Mathlib

namespace ResearchVerification.Erdos1052

/-- A single changed private field coordinate cannot equal an unchanged product. -/
theorem private_coordinate_product_ne {K : Type*} [Field K]
    (u t : K) (hu : u ≠ 0) (ht : t ≠ 0) (d : ℕ) :
    (u + t) * u ^ d ≠ u ^ (d + 1) := by
  intro h
  have he : (u + t) * u ^ d = u * u ^ d := by
    simpa only [pow_succ'] using h
  have hz : t * u ^ d = 0 := by
    calc
      t * u ^ d = (u + t) * u ^ d - u * u ^ d := by ring
      _ = 0 := by rw [he, sub_self]
  exact (mul_ne_zero ht (pow_ne_zero d hu)) hz

/-- One nonzero protected difference gives an integer gap bound without a factor 2. -/
theorem private_coordinate_gap_bound
    (G B P Q K : ℤ) (hG : 0 < G) (hB : 1 ≤ B)
    (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hP : P ≤ K) (hQ : Q ≤ K)
    (hd : G ∣ B * Q - P) (hne : B * Q - P ≠ 0) : G ≤ B * K := by
  obtain ⟨t, ht⟩ := hd
  have htn : t ≠ 0 := by
    intro h0
    apply hne
    rw [ht, h0, mul_zero]
  have hB0 : 0 ≤ B := by omega
  have hG0 : 0 ≤ G := le_of_lt hG
  have hK0 : 0 ≤ K := le_trans hP0 hP
  have hBQ : B * Q ≤ B * K := mul_le_mul_of_nonneg_left hQ hB0
  have hBQ0 : 0 ≤ B * Q := mul_nonneg hB0 hQ0
  have hKB : K ≤ B * K := by
    nlinarith [mul_nonneg (show 0 ≤ B - 1 by omega) hK0]
  by_cases htpos : 0 < t
  · have hGt : G ≤ G * t := by
      nlinarith [mul_nonneg hG0 (show 0 ≤ t - 1 by omega)]
    linarith only [ht, hGt, hBQ, hP0]
  · have hGt : G ≤ -(G * t) := by
      nlinarith [mul_nonneg hG0 (show 0 ≤ -t - 1 by omega)]
    linarith only [ht, hGt, hBQ0, hP, hKB]

/-- Multiplying all gap bounds gives the fixed-degree slice estimate. -/
theorem private_coordinate_gap_product
    (G K beta : ℕ) (L : List ℕ)
    (h : ∀ j ∈ L, G ≤ K * beta ^ j) :
    G ^ L.length ≤ K ^ L.length * beta ^ L.sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have hj : G ≤ K * beta ^ j := h j (by simp)
    have hL : ∀ k ∈ L, G ≤ K * beta ^ k := by
      intro k hk
      exact h k (by simp [hk])
    have hr := ih hL
    calc
      G ^ (j :: L).length = G ^ L.length * G := by rw [List.length_cons, pow_succ]
      _ ≤ (K ^ L.length * beta ^ L.sum) * (K * beta ^ j) :=
        Nat.mul_le_mul hr hj
      _ = K ^ (j :: L).length * beta ^ (j :: L).sum := by
        rw [List.length_cons, List.sum_cons, pow_succ, pow_add]
        ring

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.private_coordinate_product_ne
#print axioms ResearchVerification.Erdos1052.private_coordinate_gap_bound
#print axioms ResearchVerification.Erdos1052.private_coordinate_gap_product
