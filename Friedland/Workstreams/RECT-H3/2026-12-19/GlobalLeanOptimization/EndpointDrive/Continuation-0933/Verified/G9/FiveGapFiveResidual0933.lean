import FiveGapFiveGroupedBudget0933
import FiveGapFiveNear0812
namespace RectangularH3.Backwards107

/-- Remaining true-top gap five, using the actual older odd Spare and
wide even Grouped hits as well as the new exact floor-capacity Grouped hit. -/
theorem five_gap_five_residual0933 {b c : ℕ}
    (hs : Strict 5 b c)
    (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (h5 : b+5≤c)
    (hG : ¬activeGroupedHit0411 5 b c)
    (hPS : ¬allPencilSpareHit0243 5 b c) :
    b+6≤c ∨ (b=5 ∧ c=10) ∨
      ∃ m,3≤m ∧ m≤25 ∧ m≠9 ∧ b=2*m ∧ c=2*m+5 ∧
      (m<14 ∨ 5*((m+1)/3+(m-1)/3)<3*(m+1)) := by
  rcases five_gap_five_reduce0812 hs ht h5 hG hPS with h|h|⟨m,hm,hm25,hm9,hb,hc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have hBudget : m<14 ∨ 5*((m+1)/3+(m-1)/3)<3*(m+1) := by
      by_contra! hn
      exact hG (by rw [hb,hc]; exact five_gap_five_even_grouped0933 hn.1 hn.2)
    exact Or.inr (Or.inr ⟨m,hm,hm25,hm9,hb,hc,hBudget⟩)
#print axioms five_gap_five_residual0933
end RectangularH3.Backwards107
