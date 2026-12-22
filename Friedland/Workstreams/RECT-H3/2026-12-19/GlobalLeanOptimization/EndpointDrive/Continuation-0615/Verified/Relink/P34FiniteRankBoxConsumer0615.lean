import P34GlobalRankTop0615
import FiniteRankBoxConsumer0450
namespace RectangularH3.Backwards107
theorem official_p34_iff_bounded_rank_inputs0615 :
    H3Exact ↔
      RemainingUnboundedLeafInputs0450 (orderedRankTopGuard0411 p34OrderedHits0615) ∧
      FiniteRankBoxInputs0450 p34OrderedHits0615 :=
  official_p34_iff_rank_top_leaves0615.trans
    ((reduced_leaf_boxes_iff0450 _).trans
      (and_congr_right fun _ => finite_rank_box_inputs_iff0450 _))
#print axioms official_p34_iff_bounded_rank_inputs0615
end RectangularH3.Backwards107
