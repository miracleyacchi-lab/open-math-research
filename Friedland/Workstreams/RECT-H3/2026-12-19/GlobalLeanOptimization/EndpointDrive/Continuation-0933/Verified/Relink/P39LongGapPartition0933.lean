import Five812CutP380853
import G9RankTopResidual0534
import SmallWideGapBudget0853

namespace RectangularH3.Backwards107

/-- The actual P39 rank-top, high-deficit long-side obligation falls into
the minimal integer budget with strict predecessor bound. In the full G9
range the upper bound is strict as well, not merely a candidate estimate. -/
theorem p39_long_side_gap_partition0933 {a b c : ℕ}
    (hs : Strict a b c) (hc : L a b<c) (he : 3*b<deficit a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hp : scopeAfterFive8120853 a b c) :
    ∃ t, 2≤t ∧ t≤(a+1)/2 ∧ (2*(L a b+1)≤3*b → 3≤t) ∧
      (t-1)*(L a b-(t-1)+1)<deficit a b c ∧
      deficit a b c≤t*(L a b-t+1) ∧ 2*deficit a b c<a*b ∧
      (t≤5 ∨ a<2*t+1 ∨ deficit a b c<t*(L a b-t+1)) := by
  obtain ⟨t,ht,hta,hw,hlo,hhi,hE⟩ := long_side_minimal_gap_budget0853 hs hc he
  refine ⟨t,ht,hta,hw,hlo,hhi,hE,?_⟩
  by_cases h6 : 6≤t
  · by_cases ha : 2*t+1≤a
    · apply Or.inr
      apply Or.inr
      by_contra! hbad
      have hgap : deficit a b c=t*(L a b-t+1) := by omega
      have hp37 : scopeAfterFive10140812 a b c := hp.1.1
      have hp34 : scopeAfterG9FullRankTop0615 a b c := hp37.1.1.1
      have hp32 : scopeAfterEvenFiveBottom0450 a b c := hp34.1.1
      have hrem := p32_rank_top_g9_gap_remainder_zero0534 hs htop hp32 hc.le h6 ha hgap
      exact hp34.2.2 ⟨htop,hc.le,t,h6,ha,hgap,hrem⟩
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

theorem p39_small_wide_gap_partition0933 {a b c : ℕ}
    (hs : Strict a b c) (ha : 13≤a) (ha' : a≤24) (hb : 65≤b)
    (hc : L a b<c) (he : 3*b<deficit a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hp : scopeAfterFive8120853 a b c) :
    ∃ t, 3≤t ∧ t≤12 ∧ t≤(a+1)/2 ∧
      (t-1)*(L a b-(t-1)+1)<deficit a b c ∧
      deficit a b c≤t*(L a b-t+1) ∧
      (t≤5 ∨ a<2*t+1 ∨ deficit a b c<t*(L a b-t+1)) := by
  obtain ⟨t,_,hta,hw,hlo,hhi,_,hcase⟩ := p39_long_side_gap_partition0933 hs hc he htop hp
  exact ⟨t,hw (by unfold L; omega),by omega,hta,hlo,hhi,hcase⟩

#print axioms p39_long_side_gap_partition0933
#print axioms p39_small_wide_gap_partition0933
end RectangularH3.Backwards107
