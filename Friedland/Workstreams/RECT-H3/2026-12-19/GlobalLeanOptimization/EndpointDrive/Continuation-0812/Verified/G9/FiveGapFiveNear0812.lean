import FiveGapFiveGroupedBudget0812
import FiveGapFiveOdd0812
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107

/-- The entire next gap is reduced to bounded even widths, while keeping
the exact (not arbitrary) right rank representative. Only supplied actual
old Gate non-Hits are used. -/
theorem five_gap_five_reduce0812 {b c : ℕ}
    (hs : Strict 5 b c)
    (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (h5 : b+5≤c)
    (hG : ¬activeGroupedHit0411 5 b c)
    (hPS : ¬allPencilSpareHit0243 5 b c) :
    b+6≤c ∨ (b=5 ∧ c=10) ∨ ∃ m,3≤m ∧ m≤25 ∧ m≠9 ∧ b=2*m ∧ c=2*m+5 := by
  by_cases h : b+6≤c
  · exact Or.inl h
  have he : c=b+5 := by omega
  let m := b/2
  have hb := hs.ordered₁
  have hpar : b=2*m ∨ b=2*m+1 := by dsimp [m]; omega
  rcases hpar with hbE|hbO
  · apply Or.inr; apply Or.inr
    have hm3 : 3≤m := by omega
    have hm25 : m≤25 := by
      by_contra! h
      have hc : c=2*m+5 := by omega
      exact hG (by rw [hbE,hc]; exact five_gap_five_even_grouped0812 (by omega))
    have h9 : m≠9 := by
      intro h
      have hB : b=18 := by omega
      have hC : c=23 := by omega
      rw [hB,hC] at ht
      exact (by decide : 23≠smallRankHigh0225 5 18 (expected 5 18 23)) ht
    exact ⟨m,hm3,hm25,h9,hbE,by omega⟩
  · have hm : 2≤m := by omega
    have hc : c=2*m+6 := by omega
    by_cases hm3 : 3≤m
    · exact False.elim (hPS (by rw [hbO,hc]; exact five_gap_five_odd_spare0812 hm3))
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)

#print axioms five_gap_five_reduce0812
end RectangularH3.Backwards107
