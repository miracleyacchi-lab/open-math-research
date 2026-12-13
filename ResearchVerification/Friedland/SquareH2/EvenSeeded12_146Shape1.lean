import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Data
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146FactorY1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146FactorZ1
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Own000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Own005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Own010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Own015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Slope000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Slope005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Slope010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Slope015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe016
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe032
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe048
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe064
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe080
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe096
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe112
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe128
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Stripe144

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

def reduced1 : ReducedData := withFactors shapeData1 Y1 Z1

private theorem ownRows1_all : ∀ j,ownRowsCondition1 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact ownRows1_chunk0
  · exact ownRows1_chunk1
  · exact ownRows1_chunk2
  · exact ownRows1_chunk3
  · exact ownRows1_chunk4
  · exact ownRows1_chunk5
  · exact ownRows1_chunk6
  · exact ownRows1_chunk7
  · exact ownRows1_chunk8
  · exact ownRows1_chunk9
  · exact ownRows1_chunk10
  · exact ownRows1_chunk11
  · exact ownRows1_chunk12
  · exact ownRows1_chunk13
  · exact ownRows1_chunk14
  · exact ownRows1_chunk15
  · exact ownRows1_chunk16
  · exact ownRows1_chunk17
  · exact ownRows1_chunk18

private theorem ownRows1 (j : Fin 146) :
    j.val < shapeData1.own.size →
      owner compactLayout (ownAt shapeData1 (by decide : 0 < 847) j) = 1 ∧
      xInt compactLayout shapeData1.factors 1 (ownAt shapeData1 (by decide : 0 < 847) j) 0 = 1 ∧
      (ownAt shapeData1 (by decide : 0 < 847) j).val=141+j.val ∧ j.val<141 := ownRows1_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized1 : normalized compactLayout reduced1 1 847 146 (by decide) := by
  apply (normalized_iff compactLayout shapeData1 1 (by decide : 0 < 847) Y1 Z1).mpr
  intro j hj
  obtain ⟨ho,hx,he,ht⟩ := ownRows1 j hj
  refine ⟨ho,hx,?_⟩
  intro l
  have hlt : 141 ≤ (ownAt shapeData1 (by decide : 0 < 847) j).val ∧
      (ownAt shapeData1 (by decide : 0 < 847) j).val<282 := by rw [he]; omega
  have hv : (ownAt shapeData1 (by decide : 0 < 847) j).val-141=j.val := by rw [he]; omega
  have hd : (l.val=j.val) ↔ l=j := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  constructor
  · unfold Y1
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl
  · unfold Z1
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl

private theorem slope1_all : ∀ j,slopeCondition1 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact slope1_chunk0
  · exact slope1_chunk1
  · exact slope1_chunk2
  · exact slope1_chunk3
  · exact slope1_chunk4
  · exact slope1_chunk5
  · exact slope1_chunk6
  · exact slope1_chunk7
  · exact slope1_chunk8
  · exact slope1_chunk9
  · exact slope1_chunk10
  · exact slope1_chunk11
  · exact slope1_chunk12
  · exact slope1_chunk13
  · exact slope1_chunk14
  · exact slope1_chunk15
  · exact slope1_chunk16
  · exact slope1_chunk17
  · exact slope1_chunk18

private theorem slopes_eq1 : slope compactLayout shapeData1 1 (by decide : 0 < 847) = slopes1 := by
  funext j
  exact slope1_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stripes_eq1 : stripeLiteral1 = ReducedCoverStripes.stripe 146 141 slopes1 := by
  funext j
  fin_cases j
  · exact stripe1_0
  · exact stripe1_1
  · exact stripe1_2
  · exact stripe1_3
  · exact stripe1_4
  · exact stripe1_5
  · exact stripe1_6
  · exact stripe1_7
  · exact stripe1_8
  · exact stripe1_9
  · exact stripe1_10
  · exact stripe1_11
  · exact stripe1_12
  · exact stripe1_13
  · exact stripe1_14
  · exact stripe1_15
  · exact stripe1_16
  · exact stripe1_17
  · exact stripe1_18
  · exact stripe1_19
  · exact stripe1_20
  · exact stripe1_21
  · exact stripe1_22
  · exact stripe1_23
  · exact stripe1_24
  · exact stripe1_25
  · exact stripe1_26
  · exact stripe1_27
  · exact stripe1_28
  · exact stripe1_29
  · exact stripe1_30
  · exact stripe1_31
  · exact stripe1_32
  · exact stripe1_33
  · exact stripe1_34
  · exact stripe1_35
  · exact stripe1_36
  · exact stripe1_37
  · exact stripe1_38
  · exact stripe1_39
  · exact stripe1_40
  · exact stripe1_41
  · exact stripe1_42
  · exact stripe1_43
  · exact stripe1_44
  · exact stripe1_45
  · exact stripe1_46
  · exact stripe1_47
  · exact stripe1_48
  · exact stripe1_49
  · exact stripe1_50
  · exact stripe1_51
  · exact stripe1_52
  · exact stripe1_53
  · exact stripe1_54
  · exact stripe1_55
  · exact stripe1_56
  · exact stripe1_57
  · exact stripe1_58
  · exact stripe1_59
  · exact stripe1_60
  · exact stripe1_61
  · exact stripe1_62
  · exact stripe1_63
  · exact stripe1_64
  · exact stripe1_65
  · exact stripe1_66
  · exact stripe1_67
  · exact stripe1_68
  · exact stripe1_69
  · exact stripe1_70
  · exact stripe1_71
  · exact stripe1_72
  · exact stripe1_73
  · exact stripe1_74
  · exact stripe1_75
  · exact stripe1_76
  · exact stripe1_77
  · exact stripe1_78
  · exact stripe1_79
  · exact stripe1_80
  · exact stripe1_81
  · exact stripe1_82
  · exact stripe1_83
  · exact stripe1_84
  · exact stripe1_85
  · exact stripe1_86
  · exact stripe1_87
  · exact stripe1_88
  · exact stripe1_89
  · exact stripe1_90
  · exact stripe1_91
  · exact stripe1_92
  · exact stripe1_93
  · exact stripe1_94
  · exact stripe1_95
  · exact stripe1_96
  · exact stripe1_97
  · exact stripe1_98
  · exact stripe1_99
  · exact stripe1_100
  · exact stripe1_101
  · exact stripe1_102
  · exact stripe1_103
  · exact stripe1_104
  · exact stripe1_105
  · exact stripe1_106
  · exact stripe1_107
  · exact stripe1_108
  · exact stripe1_109
  · exact stripe1_110
  · exact stripe1_111
  · exact stripe1_112
  · exact stripe1_113
  · exact stripe1_114
  · exact stripe1_115
  · exact stripe1_116
  · exact stripe1_117
  · exact stripe1_118
  · exact stripe1_119
  · exact stripe1_120
  · exact stripe1_121
  · exact stripe1_122
  · exact stripe1_123
  · exact stripe1_124
  · exact stripe1_125
  · exact stripe1_126
  · exact stripe1_127
  · exact stripe1_128
  · exact stripe1_129
  · exact stripe1_130
  · exact stripe1_131
  · exact stripe1_132
  · exact stripe1_133
  · exact stripe1_134
  · exact stripe1_135
  · exact stripe1_136
  · exact stripe1_137
  · exact stripe1_138
  · exact stripe1_139
  · exact stripe1_140
  · exact stripe1_141
  · exact stripe1_142
  · exact stripe1_143
  · exact stripe1_144
  · exact stripe1_145

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers1 : covers (r:=847) (m:=146) compactLayout reduced1 1 (by decide) (by decide) := by
  apply (covers_iff compactLayout shapeData1 1 (by decide : 0 < 847) (by decide : 0 < 146) Y1 Z1).mpr
  apply ReducedCoverStripes.covers_of_codes compactLayout shapeData1 1 (by decide) (by decide)
  rw [slopes_eq1,ReducedCoverStripes.active_codes_stripes]
  change (List.ofFn stripeLiteral1).flatten = (List.ofFn (ReducedCoverStripes.stripe 146 141 slopes1)).flatten
  rw [stripes_eq1]
#print axioms normalized1
#print axioms covers1

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
