import Legacy66
import SegmentedFrontier
namespace ResearchVerification.Friedland.SquareH2.Reuse
open SquareWidthAnchors Additional
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem square : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 := by
  apply Collected.remaining.mpr
  exact ⟨fun j => dispatch verifiedCases (smallIndex j), fun j => dispatch verifiedCases (highIndex j)⟩
end ResearchVerification.Friedland.SquareH2.Reuse
#oma_guard proof ResearchVerification.Friedland.SquareH2.Reuse.square OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2
#print axioms ResearchVerification.Friedland.SquareH2.Reuse.square
