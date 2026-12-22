import P35DirectTopConsumer0711
import G9RankTopResidual0534
namespace RectangularH3.Backwards107

def DirectWideGapFree0711 (a b c : ℕ) : Prop :=
  L a b≤c → ∀ t : ℕ, 6≤t → 2*t+1≤a →
    deficit a b c≠t*(L a b-t+1)

theorem p35_direct_wide_gap_free0711 {a b c : ℕ} (hs : Strict a b c)
    (hg : P35DirectGuard0711 a b c) : DirectWideGapFree0711 a b c := by
  intro hc t ht ha hgap
  have hrem := p32_rank_top_g9_gap_remainder_zero0534 hs hg.2 hg.1.1.1.1 hc ht ha hgap
  exact hg.1.1.2.2 ⟨hg.2,hc,t,ht,ha,hgap,hrem⟩

#print axioms p35_direct_wide_gap_free0711
end RectangularH3.Backwards107
