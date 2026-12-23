import FiveGapFiveSmallGrouped0933
import SmallDeficitMatching0258
namespace RectangularH3.Backwards107

/-- Pure residue/packet consumer separated from the bulky P39 root so that
the finite integer case split is checked without the root import union. -/
theorem five_gap_five_narrow_of_residual0933 {b c : ℕ}
    (hs : Strict 5 b c)
    (hG : ¬activeGroupedHit0411 5 b c)
    (hM : ¬allBoundaryMatchingHit0702 5 b c)
    (hR : b+6≤c ∨ (b=5 ∧ c=10) ∨
      ∃ m,3≤m ∧ m≤25 ∧ m≠9 ∧ b=2*m ∧ c=2*m+5 ∧
      (m<14 ∨ 5*((m+1)/3+(m-1)/3)<3*(m+1))) :
    b+6≤c ∨ (b=5 ∧ c=10) ∨
      ∃ m, (m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=15 ∨ m=16 ∨ m=18 ∨ m=21) ∧
        b=2*m ∧ c=2*m+5 := by
  rcases hR with h|h|⟨m,hm,hm25,hm9,hb,hc,hBudget⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have hm10 : 10≤m := by
      by_contra! hn
      by_cases h8 : m=8
      · have he : deficit 5 b c=2*L 5 b := by
          rw [hb,hc,h8]
          decide +kernel
        exact hM (matching_hit_deficit_multiple0258 hs (t:=2) (by decide)
            (by have := hs.ordered₁; omega) he)
      · exact hG (by rw [hb,hc]; exact five_gap_five_small_even_grouped0933 hm (by omega))
    have hcase : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=15 ∨ m=16 ∨ m=18 ∨ m=21 := by
      have hall : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 := by omega
      rcases hall with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    exact Or.inr (Or.inr ⟨m,hcase,hb,hc⟩)
#print axioms five_gap_five_narrow_of_residual0933
end RectangularH3.Backwards107
