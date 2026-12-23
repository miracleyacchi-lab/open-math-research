import FiveGapThreeHits0711
import FiveGapFourNear0812
import SmallDeficitMatching0258
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107

/-- All small a=5 gaps vanish at a true rank top under the actual
ancestor non-Hits and the three accepted singleton exclusions. No finite
matrix search or lower-clamp assumption is used. -/
theorem five_true_right_gap_of_inputs0933 {b c : ℕ}
    (hs : Strict 5 b c) (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (hM : ¬allBoundaryMatchingHit0702 5 b c)
    (hPS : ¬allPencilSpareHit0243 5 b c)
    (hOP : ¬oddPencilActualHit2320 5 b c)
    (hA : ¬activePermutationHit0338 5 b c)
    (hG : ¬activeGroupedHit0411 5 b c)
    (hfirst : b=5 → c=6 → False)
    (hbottom : 10≤b → c=b+1 → False)
    (hOdd : ¬(∃ m : ℕ, 2≤m ∧ b=2*m+1 ∧ c=2*m+3))
    (hEven : ¬(∃ m : ℕ, 5≤m ∧ b=2*m ∧ c=2*m+2))
    (h812 : b=8 → c=12 → False)
    (h1014 : b=10 → c=14 → False)
    (h1216 : b=12 → c=16 → False) : b+5≤c := by
  have hb := hs.ordered₁
  have hbc := hs.ordered₂
  have h2 : b+2≤c := by
    by_contra! hn
    have hc : c=b+1 := by omega
    by_cases hh : 10≤b
    · exact hbottom hh hc
    · have hB : b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
      rw [hc] at hfirst hM
      rcases hB with rfl|rfl|rfl|rfl|rfl
      · exact hfirst rfl rfl
      all_goals
        apply hM
        left
        unfold Boundary.Matching.Gate Boundary.Matching.maxOwners L
        decide +kernel
  have h4 : b+4≤c := by
    by_contra! hshort
    have h : c=b+2 ∨ c=b+3 := by omega
    let m := b/2
    have hpar : b=2*m ∨ b=2*m+1 := by dsimp [m];omega
    rcases h with h|h <;> rcases hpar with he|ho
    · by_cases hm : 5≤m
      · exact hEven ⟨m,hm,he,by omega⟩
      · have hb68 : b=6 ∨ b=8 := by omega
        rcases hb68 with rfl|rfl <;> subst c <;> exact ((by decide : _ ≠ _) ht)
    · exact hOdd ⟨m,by omega,ho,by omega⟩
    · have hm : 3≤m := by omega
      have hs' : Strict 5 (2*m) (2*m+3) := by simpa only [←he,←h] using hs
      exact hPS (by simpa only [←he,←h] using five_gap_three_even_spare0711 hm hs')
    · have hm : 2≤m := by omega
      have hc : c=2*m+4 := by omega
      exact hOP (by simpa only [←ho,←hc] using five_gap_three_odd_pencil0711 hm)
  have hNotMultiple : deficit 5 b c≠2*L 5 b :=
    fun he => hM (matching_hit_deficit_multiple0258 hs (t:=2) (by decide) (by omega) he)
  rcases five_gap_four_reduce0812 hs h4 hA hG hNotMultiple with h|⟨m,hm4,hm6,hb,hc⟩
  · exact h
  · have hm : m=4∨m=5∨m=6 := by omega
    rcases hm with rfl|rfl|rfl
    · exact (h812 (by omega) (by omega)).elim
    · exact (h1014 (by omega) (by omega)).elim
    · exact (h1216 (by omega) (by omega)).elim

#print axioms five_true_right_gap_of_inputs0933
end RectangularH3.Backwards107
