import P33GlobalRankTop0534
import FiniteRankBoxConsumer0450
namespace RectangularH3.Backwards107
theorem official_p33_iff_bounded_rank_inputs0534 :
    H3Exact ↔
      RemainingUnboundedLeafInputs0450 (orderedRankTopGuard0411 p33OrderedHits0534) ∧
      FiniteRankBoxInputs0450 p33OrderedHits0534 :=
  official_p33_iff_rank_top_leaves0534.trans
    ((reduced_leaf_boxes_iff0450 _).trans
      (and_congr_right fun _ => finite_rank_box_inputs_iff0450 _))
#print axioms official_p33_iff_bounded_rank_inputs0534
end RectangularH3.Backwards107
