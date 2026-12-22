import FiveGapThreeHits0711
import P26GlobalRankTop0258

namespace RectangularH3.Backwards107

/-- Exact short-gap reduction, with the canonical right endpoint and lower
clamp excluded. The disjunction distinguishes old ancestry from new
gap-two cuts. It does not assert any point outside these hypotheses. -/
theorem five_gap_le_three_alternatives0711 {b c : ℕ}
    (hs : Strict 5 b c)
    (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (hl : b+1<smallRankLow0225 5 b (expected 5 b c))
    (hle : c≤b+3) :
    (∃ m : ℕ, 2≤m ∧ b=2*m+1 ∧ c=2*m+3) ∨
    (∃ m : ℕ, 5≤m ∧ b=2*m ∧ c=2*m+2) ∨
    allPencilSpareHit0243 5 b c ∨ oddPencilActualHit2320 5 b c := by
  have hb := hs.ordered₁
  have hbc := hs.ordered₂
  have hr := strict_rank_range0143 hs
  have hlow := ((strict_rank_window_all0258 hs.first hb hr.1 hr.2).mp ⟨hs,rfl⟩).1
  have h : c=b+2 ∨ c=b+3 := by omega
  let m := b/2
  have hpar : b=2*m ∨ b=2*m+1 := by dsimp [m];omega
  rcases h with h|h <;> rcases hpar with he|ho
  · by_cases hm : 5≤m
    · exact Or.inr (Or.inl ⟨m,hm,he,by omega⟩)
    · have hb68 : b=6 ∨ b=8 := by omega
      rcases hb68 with rfl|rfl <;> subst c <;> exact False.elim ((by decide : _ ≠ _) ht)
  · exact Or.inl ⟨m,by omega,ho,by omega⟩
  · apply Or.inr; apply Or.inr; apply Or.inl
    have hm : 3≤m := by omega
    have hs' : Strict 5 (2*m) (2*m+3) := by simpa only [←he,←h] using hs
    simpa only [←he,←h] using five_gap_three_even_spare0711 hm hs'
  · apply Or.inr; apply Or.inr; apply Or.inr
    have hm : 2≤m := by omega
    have hc : c=2*m+4 := by omega
    simpa only [←ho,←hc] using five_gap_three_odd_pencil0711 hm

theorem five_gap_at_least_four0711 {b c : ℕ}
    (hs : Strict 5 b c)
    (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (hl : b+1<smallRankLow0225 5 b (expected 5 b c))
    (hOdd : ¬(∃ m : ℕ, 2≤m ∧ b=2*m+1 ∧ c=2*m+3))
    (hEven : ¬(∃ m : ℕ, 5≤m ∧ b=2*m ∧ c=2*m+2))
    (hPS : ¬ allPencilSpareHit0243 5 b c)
    (hOP : ¬ oddPencilActualHit2320 5 b c) : b+4≤c := by
  by_contra! h
  rcases five_gap_le_three_alternatives0711 hs ht hl (by omega) with h|h|h|h
  · exact hOdd h
  · exact hEven h
  · exact hPS h
  · exact hOP h

#print axioms five_gap_le_three_alternatives0711
#print axioms five_gap_at_least_four0711
end RectangularH3.Backwards107
