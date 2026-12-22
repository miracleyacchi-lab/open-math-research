import RankIntervalBoxInputs0534
import P33FiniteRankBoxConsumer0534
import G9RankTopResidual0534

namespace RectangularH3.Backwards107

def P33GapFilteredBoxInputs0534 : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r →
    FiniteRankBox0450 a b r →
    expected a b (L a b+5)≤r → r<(a-3)*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    (∀ hit ∈ p33OrderedHits0534, ¬hit a b (smallRankHigh0225 a b r)) →
    (∀ t : ℕ, 6≤t → 2*t+1≤a → a*b-r=t*(L a b-t+1) →
      (r-smallRankHigh0225 a b r)%(t-1)=0) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem p33_gap_filtered_box_inputs_iff0534 :
    RankIntervalBoxInputs0534 p33OrderedHits0534 ↔ P33GapFilteredBoxInputs0534 := by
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
    have hp := ((p33_rank_top_scope_exact0534 hs hr hR he rfl).mpr hcuts).1
    have htop : smallRankHigh0225 a b r = smallRankHigh0225 a b (expected a b (smallRankHigh0225 a b r)) := by rw [he]
    have hcl := (rank_top_lower_leaf_boundary0534 hA hb hR).mpr hl
    apply h a b r ha hb hr hbox hl hd hw hcuts
    intro t ht hat hgap
    have hgap' : deficit a b (smallRankHigh0225 a b r)=t*(L a b-t+1) := by
      unfold deficit
      rwa [he]
    have HH := p32_rank_top_g9_gap_remainder_zero0534 hs htop hp.1 (by omega) ht hat hgap'
    rwa [he] at HH

theorem official_p33_iff_gap_filtered_rank_boxes0534 :
    H3Exact ↔ RemainingUnboundedLeafInputs0450
      (orderedRankTopGuard0411 p33OrderedHits0534) ∧ P33GapFilteredBoxInputs0534 :=
  official_p33_iff_bounded_rank_inputs0534.trans
    (and_congr_right fun _ => (rank_interval_box_inputs_iff0534 _).trans p33_gap_filtered_box_inputs_iff0534)

#print axioms p33_gap_filtered_box_inputs_iff0534
#print axioms official_p33_iff_gap_filtered_rank_boxes0534
end RectangularH3.Backwards107
