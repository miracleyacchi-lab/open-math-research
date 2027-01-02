import OfficialParts
import U2MultiResult
namespace RectangularH3.U2Jan.PublishedSplit
open Endpoint
set_option Elab.async false
set_option maxHeartbeats 10000000

def residual2 := ∀ a b c, MultiFinite113.Remaining a b c → Radial a b c (expected a b c)

theorem part2 : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H2 ↔ residual2 :=
  finite_exact.trans MultiFinite113.endpoint

theorem explicit_table : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H2 ↔ ∀ a b c, (a,b,c)∈MultiFinite113.left →
    Narrow.Left a b c → MultiPlane.check a b c=false → Radial a b c (expected a b c) :=
  finite_exact.trans MultiFinite113.finite_iff

theorem remaining_three :
    (OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H2 ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H3 ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H4) ↔
    (residual2 ∧ residual3 ∧ residual4) :=
  and_congr part2 (and_congr part3 part4)

theorem reduce (f:residual2) (g:residual3) (h:residual4) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3.H2 :=
  OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.main first (part2.mpr f) (part3.mpr g) (part4.mpr h)

#print axioms part2
#print axioms explicit_table
#print axioms remaining_three
#print axioms reduce
end RectangularH3.U2Jan.PublishedSplit
