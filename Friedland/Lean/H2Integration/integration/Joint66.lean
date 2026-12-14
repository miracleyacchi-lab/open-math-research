import SharedRect
import SegmentedFrontier
/-! Exact remaining conditions for both H2 statements. -/
namespace FriedlandIntegration
open ResearchVerification.Friedland.RectH2.FourierPoles
open ResearchVerification.Friedland.SquareH2.Collected
open ResearchVerification.Friedland.SquareH2.Additional

theorem snapshot66 :
    (OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ∧
     OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2) ↔
    (smallTarget ∧ highTarget) ∧
     OutsideSplit ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 :=
  and_congr remaining after_split

#print axioms snapshot66
end FriedlandIntegration
