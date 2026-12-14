import SquareAll
import RectBundle

/-! Combined research entry point. The two explicit inputs are the unresolved
rectangular cases. The square theorem comes from the original 66 references. -/
namespace FriedlandIntegration
open ResearchVerification.Friedland.RectH2.FourierPoles

def Both : Prop :=
  OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ∧
  OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2

theorem both_iff : Both ↔ ResidualZero ∧
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 := by
  constructor
  · exact fun h => reduced_iff.mp h.2
  · exact fun h => ⟨ResearchVerification.Friedland.SquareH2.Reuse.square,reduced_iff.mpr h⟩

#print axioms both_iff
end FriedlandIntegration
