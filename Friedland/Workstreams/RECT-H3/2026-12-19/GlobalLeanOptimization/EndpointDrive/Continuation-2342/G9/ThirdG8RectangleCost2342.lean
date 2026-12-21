import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

namespace RectangularH3.ThirdG9

/-- Number of independent tests for the complete ordered rank-r
rectangle, expressed by the exact integer half-rank coordinates. -/
def g8RectangleCost2342 (m k : ℤ) : ℤ :=
  m*m - max 0 (m-k/2) * max 0 (m-(k+1)/2)

/-- The three admissible first-centre gains cannot undercut the
whole-rectangle cost when every remaining edge is present. This is
the complete-tail endpoint in the exact G8 affine induction. -/
theorem g8_complete_tail_2342 (m k : ℤ) (hm : 0 ≤ m) (hk : 1 ≤ k) :
    g8RectangleCost2342 (m+1) k ≤ 2*k + g8RectangleCost2342 m k ∧
    g8RectangleCost2342 (m+1) k ≤ k+m + g8RectangleCost2342 m (k-1) ∧
    (2 ≤ k → g8RectangleCost2342 (m+1) k ≤ 1+2*m + g8RectangleCost2342 m (k-2)) := by
  have hp := Int.emod_nonneg k (by decide : (2:ℤ) ≠ 0)
  have ht := Int.emod_lt_of_pos k (by decide : (0:ℤ) < 2)
  constructor
  · by_cases h0 : k % 2 = 0
    · have h : (k+1)/2 = k/2 := by omega
      simp only [g8RectangleCost2342,h]
      by_cases e : m < k/2
      · rw [max_eq_left (by omega : m+1-k/2 ≤ 0), max_eq_left (by omega : m-k/2 ≤ 0)]
        have hn : 2*m+1 ≤ 2*k := by omega
        nlinarith
      · rw [max_eq_right (by omega : 0 ≤ m+1-k/2), max_eq_right (by omega : 0 ≤ m-k/2)]
        have he : 2*(k/2) ≤ 2*k := by omega
        nlinarith
    · have h : (k+1)/2 = k/2+1 := by omega
      simp only [g8RectangleCost2342,h]
      by_cases e : m < k/2
      · have hA : max 0 (m+1-k/2) = 0 := max_eq_left (by omega)
        have hB : max 0 (m-k/2) = 0 := max_eq_left (by omega)
        rw [hA,hB]
        have hn : 2*m+1 ≤ 2*k := by omega
        nlinarith
      · by_cases e' : m = k/2
        · have hA : max 0 (m+1-(k/2+1)) = 0 := max_eq_left (by omega)
          have hB : max 0 (m-k/2) = 0 := max_eq_left (by omega)
          rw [hA,hB]
          have hn : 2*m+1 ≤ 2*k := by omega
          nlinarith
        · rw [max_eq_right (by omega : 0 ≤ m+1-k/2),
            max_eq_right (by omega : 0 ≤ m+1-(k/2+1)),
            max_eq_right (by omega : 0 ≤ m-k/2),
            max_eq_right (by omega : 0 ≤ m-(k/2+1))]
          have he : 2*(k/2)+1 ≤ 2*k := by omega
          nlinarith
  constructor
  · have hb : (k-1+1)/2 = k/2 := by omega
    by_cases h0 : k % 2 = 0
    · have hc : (k-1)/2 = k/2-1 := by omega
      have hd : (k+1)/2 = k/2 := by omega
      simp only [g8RectangleCost2342,hb,hc,hd]
      by_cases e : m+1 < k/2
      · rw [max_eq_left (by omega : m+1-k/2 ≤ 0), max_eq_left (by omega : m-(k/2-1) ≤ 0)]
        have he : 2*m+1 ≤ k+m := by omega
        nlinarith
      · by_cases e' : m < k/2
        · rw [max_eq_left (by omega : m+1-k/2 ≤ 0), max_eq_left (by omega : m-(k/2-1) ≤ 0)]
          have he : 2*m+1 ≤ k+m := by omega
          nlinarith
        · rw [max_eq_right (by omega : 0 ≤ m+1-k/2),max_eq_right (by omega : 0 ≤ m-(k/2-1)),
            max_eq_right (by omega : 0 ≤ m-k/2)]
          have he : k/2 ≤ k := by omega
          nlinarith
    · have hc : (k-1)/2 = k/2 := by omega
      have hd : (k+1)/2 = k/2+1 := by omega
      simp only [g8RectangleCost2342,hb,hc,hd]
      by_cases e : m < k/2
      · have hA : max 0 (m+1-k/2) = 0 := max_eq_left (by omega)
        have hB : max 0 (m-k/2) = 0 := max_eq_left (by omega)
        rw [hA,hB]
        have he : 2*m+1 ≤ k+m := by omega
        nlinarith
      · rw [max_eq_right (by omega : 0 ≤ m+1-k/2),
            max_eq_right (by omega : 0 ≤ m+1-(k/2+1)),max_eq_right (by omega : 0 ≤ m-k/2)]
        have he : k/2+1 ≤ k := by omega
        nlinarith
  · intro _
    have h0 : (k-2)/2 = k/2-1 := by omega
    have h1 : (k-2+1)/2 = (k+1)/2-1 := by omega
    have hA : m-(k/2-1) = m+1-k/2 := by ring
    have hB : m-((k+1)/2-1) = m+1-(k+1)/2 := by ring
    simp only [g8RectangleCost2342,h0,h1,hA,hB]
    nlinarith

#print axioms g8_complete_tail_2342
end RectangularH3.ThirdG9
