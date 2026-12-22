import P32GlobalRankTop0450
import FiniteRankBoxConsumer0450
namespace RectangularH3.Backwards107
theorem official_p32_iff_bounded_rank_inputs0450 :
    H3Exact ↔
      RemainingUnboundedLeafInputs0450 (orderedRankTopGuard0411 p32OrderedHits0450) ∧
      FiniteRankBoxInputs0450 p32OrderedHits0450 :=
  official_p32_iff_rank_top_leaves0450.trans
    ((reduced_leaf_boxes_iff0450 _).trans
      (and_congr_right fun _ => finite_rank_box_inputs_iff0450 _))
#print axioms official_p32_iff_bounded_rank_inputs0450
end RectangularH3.Backwards107
