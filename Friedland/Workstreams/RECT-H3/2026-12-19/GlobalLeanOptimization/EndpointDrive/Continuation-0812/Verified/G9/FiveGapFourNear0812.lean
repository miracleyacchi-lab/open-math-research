import FiveGapFourActive0711
import FiveGapFourGroupedSmall0711
namespace RectangularH3.Backwards107

/-- Arithmetic continuation of the already accepted gap-at-least-four
reduction. Only the two corresponding actual ancestor predicates are
needed; no cumulative root or expanded 99-cut list is imported. -/
theorem five_gap_four_reduce0812 {b c : ℕ} (hs : Strict 5 b c) (h4 : b+4≤c)
    (hA : ¬activePermutationHit0338 5 b c)
    (hG : ¬activeGroupedHit0411 5 b c)
    (hNotMultiple : deficit 5 b c≠2*L 5 b) :
    b+5≤c ∨ ∃ m,4≤m ∧ m≤6 ∧ b=2*m ∧ c=2*m+4 := by
  by_cases h : b+5≤c
  · exact Or.inl h
  have he : c=b+4 := by omega
  apply Or.inr
  let m := b/2
  have hb := hs.ordered₁
  have hpar : b=2*m ∨ b=2*m+1 := by dsimp [m]; omega
  rcases hpar with hbE|hbO
  · have hm4 : 4≤m := by
      by_contra! h
      have hB : b=6 := by omega
      have hC : c=10 := by omega
      exact hG (by rw [hB,hC]; exact five_6_10_grouped0711)
    have hm7 : m≤7 := by
      by_contra! h
      have hC : c=2*m+4 := by omega
      exact hA (by rw [hbE,hC]; exact five_gap_four_even_active0711 (by omega))
    have hm6 : m≤6 := by
      by_contra! h
      have hB : b=14 := by omega
      have hC : c=18 := by omega
      exact hNotMultiple (by rw [hB,hC]; decide +kernel)
    exact ⟨m,hm4,hm6,hbE,by omega⟩
  · have hm : 2≤m := by omega
    have hc : c=2*m+5 := by omega
    exact False.elim (hA (by rw [hbO,hc]; exact five_gap_four_odd_active0711 hm))

#print axioms five_gap_four_reduce0812
end RectangularH3.Backwards107
