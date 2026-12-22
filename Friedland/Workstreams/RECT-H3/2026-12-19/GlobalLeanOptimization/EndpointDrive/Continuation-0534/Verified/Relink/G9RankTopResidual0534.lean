import G9RankTopBudget0534
import EvenFiveCutP310450

namespace RectangularH3.Backwards107

/-- The original *actual* P32 scope loses the entire positive-remainder
wide-exact-gap branch, including its finite-box A/B/C portion. -/
theorem p32_rank_top_g9_gap_remainder_zero0534 {a b c t : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hp : scopeAfterEvenFiveBottom0450 a b c)
    (hc : L a b≤c) (ht : 6≤t) (ha : 2*t+1≤a)
    (hgap : deficit a b c=t*(L a b-t+1)) :
    (expected a b c-c)%(t-1)=0 := by
  by_contra hn
  have hg := g9_wide_rank_top_budget0534 hs htop hc ht ha hgap hn
  have hbase : scopeAfterP38WideG9Centered1571818 a b c := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  obtain ⟨⟨⟨⟨_,_,hE⟩,_,hO⟩,_,hM⟩,_,_⟩ := hbase
  exact (g9_wide_budget_union_exact1818 (a:=a) hs.ordered₂).mpr hg |>.elim hE (fun h' => h'.elim hO hM)

#print axioms g9_wide_rank_top_budget0534
#print axioms p32_rank_top_g9_gap_remainder_zero0534
end RectangularH3.Backwards107
