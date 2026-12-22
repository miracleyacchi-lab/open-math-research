import RankIntervalBoxInputs0534
import P32FiniteRankBoxConsumer0450

namespace RectangularH3.Backwards107

theorem official_p32_iff_rank_interval_boxes0534 :
    H3Exact ↔ RemainingUnboundedLeafInputs0450
      (orderedRankTopGuard0411 p32OrderedHits0450) ∧
      RankIntervalBoxInputs0534 p32OrderedHits0450 :=
  official_p32_iff_bounded_rank_inputs0450.trans
    (and_congr_right fun _ => rank_interval_box_inputs_iff0534 _)

#print axioms official_p32_iff_rank_interval_boxes0534
end RectangularH3.Backwards107
