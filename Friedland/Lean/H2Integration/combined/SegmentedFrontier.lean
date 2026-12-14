import Accounting
import SegmentedProofs
import Axes
namespace ResearchVerification.Friedland.SquareH2.Collected
open SquareWidthAnchors Additional
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checked : Known := by
  intro j
  fin_cases j
  · exact witness1728
  · exact witness1800
  · exact witness1000
  · exact witness2048
  · exact witness648
  · exact witness800
  · exact witness900
  · exact witness1296
  · exact witness1331
  · exact witness729
  · exact witness1089
  · exact witness2025
  · exact witness1584
  · exact big2197
  · exact rank2352
  · exact rank2475
  · exact rank2548
  · exact rank2560
  · exact rank2744
  · exact rank2816
  · exact rank3150
  · exact rank4046
  · exact rank3375
  · exact rank3584
  · exact rank3468
  · exact rank2890
  · exact rank2916
  · exact rank3179
  · exact rank2925
  · exact rank3757
  · exact rank3969
  · exact rank3328
  · exact rank4212

theorem complete_width : WidthStep := width ClosedAxes.by_width checked

theorem remaining :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ↔
      smallTarget ∧ highTarget := square_split complete_width

theorem high_outside (a m : ℕ) (ha : 14 ≤ a) (hm : a ≤ m)
    (h : ∀ j, large j ≠ (a,m)) : BoundedSquare a m :=
  outside_table complete_width a m ha hm h

#print axioms checked
#print axioms complete_width
#print axioms remaining
#print axioms high_outside
end ResearchVerification.Friedland.SquareH2.Collected
