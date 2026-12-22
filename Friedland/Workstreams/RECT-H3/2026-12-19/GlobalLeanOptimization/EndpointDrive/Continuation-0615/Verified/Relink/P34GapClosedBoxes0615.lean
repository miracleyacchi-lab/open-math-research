import RankIntervalBoxInputs0534
import P34FiniteRankBoxConsumer0615
import G9RankTopResidual0534

namespace RectangularH3.Backwards107

/-- Exact wide G9 gap at a true rank top is no longer a residual
obligation, both Euclidean branches having actual grid proofs. -/
theorem no_wide_exact_gap_p34_0615 {a b c t : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hp : scopeAfterG9FullRankTop0615 a b c)
    (hc : L a b≤c) (ht : 6≤t) (ha : 2*t+1≤a) :
    deficit a b c≠t*(L a b-t+1) := by
  intro hgap
  have hrem := p32_rank_top_g9_gap_remainder_zero0534 hs htop hp.1.1 hc ht ha hgap
  exact hp.2.2 ⟨htop,hc,t,ht,ha,hgap,hrem⟩

def P34GapClosedBoxInputs0615 : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r →
    FiniteRankBox0450 a b r →
    expected a b (L a b+5)≤r → r<(a-3)*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    (∀ hit ∈ p34OrderedHits0615, ¬hit a b (smallRankHigh0225 a b r)) →
    (∀ t : ℕ, 6≤t → 2*t+1≤a → a*b-r≠t*(L a b-t+1)) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem p34_gap_closed_box_inputs_iff0615 :
    RankIntervalBoxInputs0534 p34OrderedHits0615 ↔ P34GapClosedBoxInputs0615 := by
  constructor
  · intro h a b r ha hb hr hbox hl hd hw hcuts _
    exact h a b r ha hb hr hbox hl hd hw hcuts
  · intro h a b r ha hb hr hbox hl hd hw hcuts
    have hA : 13≤a := by rcases hbox with hbox|hbox|hbox <;> omega
    have hprod : (a-3)*b+3*b=a*b := by
      calc (a-3)*b+3*b = (a-3+3)*b := (Nat.add_mul _ _ _).symm
        _ = a*b := by rw [show a-3+3=a by omega]
    have hR : r<a*b := by omega
    obtain ⟨hs,he⟩ := rank_top_window_strict0338 ha hb hr hR hw
    have hp := ((p34_rank_top_scope_exact0615 hs hr hR he rfl).mpr hcuts).1
    have htop : smallRankHigh0225 a b r = smallRankHigh0225 a b (expected a b (smallRankHigh0225 a b r)) := by rw [he]
    have hcl := (rank_top_lower_leaf_boundary0534 hA hb hR).mpr hl
    apply h a b r ha hb hr hbox hl hd hw hcuts
    intro t ht hat hgap
    have hgap' : deficit a b (smallRankHigh0225 a b r)=t*(L a b-t+1) := by
      unfold deficit
      rwa [he]
    exact no_wide_exact_gap_p34_0615 hs htop hp (by omega) ht hat hgap'

theorem official_p34_iff_gap_closed_rank_boxes0615 :
    H3Exact ↔ RemainingUnboundedLeafInputs0450
      (orderedRankTopGuard0411 p34OrderedHits0615) ∧ P34GapClosedBoxInputs0615 :=
  official_p34_iff_bounded_rank_inputs0615.trans
    (and_congr_right fun _ => (rank_interval_box_inputs_iff0534 _).trans p34_gap_closed_box_inputs_iff0615)

#print axioms no_wide_exact_gap_p34_0615
#print axioms p34_gap_closed_box_inputs_iff0615
#print axioms official_p34_iff_gap_closed_rank_boxes0615
end RectangularH3.Backwards107
