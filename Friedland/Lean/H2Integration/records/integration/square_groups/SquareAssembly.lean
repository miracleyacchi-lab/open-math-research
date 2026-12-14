import SeedGroup0
import SeedGroup1
import SeedGroup2
import SeedGroup3
import SeedGroup4
import SeedGroup5
import SeedGroup6
import SeedGroup7
import SeedGroup8
import SeedGroup9
import SeedGroup10
import SeedGroup11
import SeedGroup12
import SeedGroup13
import SeedGroup14
import SeedGroup15
import SeedGroup16
import SeedGroup17
import SeedGroup18
import SeedGroup19
import SeedGroup20
import SeedGroup21
import SeedGroup22
import SeedGroup23
import SeedGroup24
import SeedGroup25
import SeedGroup26
import SeedGroup27
import SeedGroup28
import SeedGroup29
import SeedGroup30
import SeedGroup31
import SeedGroup32
import SeedGroup33
import SeedGroup34
import SeedGroup35
import SeedGroup36
import Bundle8_33
import SeedGroup38
import SeedGroup39
import SeedGroup40
import SeedGroup41
import SeedGroup42
import SeedGroup43
import SeedGroup44
import SeedGroup45
import SeedGroup46
import SeedGroup47
import SeedGroup48
import SeedGroup49
import SeedGroup50
import SeedGroup51
import SeedGroup52
import SeedGroup53
import SeedGroup54
import SeedGroup55
import SeedGroup56
import SeedGroup57
import SeedGroup58
import SeedGroup59
import SeedGroup60
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem all_cases : ∀ i,compactCheck i := by
  intro i
  fin_cases i
  · exact verified_23_26
  · exact verified_21_23
  · exact verified_23_24
  · exact verified_21_26
  · exact verified_22_25
  · exact verified_18_26
  · exact verified_23_23
  · exact verified_15_26
  · exact verified_20_21
  · exact verified_18_21
  · exact verified_18_28
  · exact verified_17_35
  · exact verified_19_23
  · exact verified_22_26
  · exact verified_20_20
  · exact verified_20_34
  · exact verified_14_22
  · exact verified_12_71
  · exact verified_12_45
  · exact verified_12_46
  · exact verified_14_21
  · exact verified_14_23
  · exact verified_12_70
  · exact verified_14_26
  · exact verified_12_33
  · exact verified_10_76
  · exact verified_12_25
  · exact verified_12_26
  · exact verified_16_20
  · exact verified_10_36
  · exact verified_10_77
  · exact verified_10_37
  · exact verified_12_146
  · exact verified_10_24
  · exact verified_12_34
  · exact verified_12_145
  · exact verified_8_34
  · exact verified_8_33
  · exact verified_9_41
  · exact verified_11_23
  · exact verified_11_31
  · exact verified_11_60
  · exact verified_11_144
  · exact verified_13_24
  · exact verified_13_30
  · exact verified_13_36
  · exact verified_13_48
  · exact verified_13_83
  · exact verified_13_153
  · exact verified_9_28
  · exact verified_9_70
  · exact verified_11_26
  · exact verified_11_45
  · exact verified_11_85
  · exact verified_13_23
  · exact verified_13_27
  · exact verified_13_33
  · exact verified_13_41
  · exact verified_13_66
  · exact verified_13_108
  · exact verified_13_258

theorem square_h2 :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 :=
  square_from_compact all_cases
#print axioms all_cases
#print axioms square_h2
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
