import G9FullCutP330615
import FiveGapTwoEvenValid0615
namespace RectangularH3.Backwards107
def scopeAfterGapTwoEven0615 : Scope :=
  afterHit scopeAfterG9FullRankTop0615 fiveGapTwoEvenHit0615

theorem official_after_gap_two_even_0615 : H3Exact ↔ Ends scopeAfterGapTwoEven0615 :=
  official_after_g9_full_rank_top_0615.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_five_gap_two_even0615)).trans all_iff_ends)
#print axioms official_after_gap_two_even_0615
end RectangularH3.Backwards107
