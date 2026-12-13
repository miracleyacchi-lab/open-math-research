import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Data
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145FactorY2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145FactorZ2
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Own000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Own005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Own010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Own015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Slope000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Slope005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Slope010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Slope015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe016
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe032
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe048
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe064
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe080
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe096
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe112
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe128
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Stripe144

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

def reduced2 : ReducedData := withFactors shapeData2 Y2 Z2

private theorem ownRows2_all : ∀ j,ownRowsCondition2 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact ownRows2_chunk0
  · exact ownRows2_chunk1
  · exact ownRows2_chunk2
  · exact ownRows2_chunk3
  · exact ownRows2_chunk4
  · exact ownRows2_chunk5
  · exact ownRows2_chunk6
  · exact ownRows2_chunk7
  · exact ownRows2_chunk8
  · exact ownRows2_chunk9
  · exact ownRows2_chunk10
  · exact ownRows2_chunk11
  · exact ownRows2_chunk12
  · exact ownRows2_chunk13
  · exact ownRows2_chunk14
  · exact ownRows2_chunk15
  · exact ownRows2_chunk16
  · exact ownRows2_chunk17
  · exact ownRows2_chunk18

private theorem ownRows2 (j : Fin 145) :
    j.val < shapeData2.own.size →
      owner compactLayout (ownAt shapeData2 (by decide : 0 < 841) j) = 2 ∧
      xInt compactLayout shapeData2.factors 2 (ownAt shapeData2 (by decide : 0 < 841) j) 0 = 1 ∧
      (ownAt shapeData2 (by decide : 0 < 841) j).val=280+j.val ∧ j.val<140 := ownRows2_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : normalized compactLayout reduced2 2 841 145 (by decide) := by
  apply (normalized_iff compactLayout shapeData2 2 (by decide : 0 < 841) Y2 Z2).mpr
  intro j hj
  obtain ⟨ho,hx,he,ht⟩ := ownRows2 j hj
  refine ⟨ho,hx,?_⟩
  intro l
  have hlt : 280 ≤ (ownAt shapeData2 (by decide : 0 < 841) j).val ∧
      (ownAt shapeData2 (by decide : 0 < 841) j).val<420 := by rw [he]; omega
  have hv : (ownAt shapeData2 (by decide : 0 < 841) j).val-280=j.val := by rw [he]; omega
  have hd : (l.val=j.val) ↔ l=j := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  constructor
  · unfold Y2
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl
  · unfold Z2
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl

private theorem slope2_all : ∀ j,slopeCondition2 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact slope2_chunk0
  · exact slope2_chunk1
  · exact slope2_chunk2
  · exact slope2_chunk3
  · exact slope2_chunk4
  · exact slope2_chunk5
  · exact slope2_chunk6
  · exact slope2_chunk7
  · exact slope2_chunk8
  · exact slope2_chunk9
  · exact slope2_chunk10
  · exact slope2_chunk11
  · exact slope2_chunk12
  · exact slope2_chunk13
  · exact slope2_chunk14
  · exact slope2_chunk15
  · exact slope2_chunk16
  · exact slope2_chunk17
  · exact slope2_chunk18

private theorem slopes_eq2 : slope compactLayout shapeData2 2 (by decide : 0 < 841) = slopes2 := by
  funext j
  exact slope2_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stripes_eq2 : stripeLiteral2 = ReducedCoverStripes.stripe 145 140 slopes2 := by
  funext j
  fin_cases j
  · exact stripe2_0
  · exact stripe2_1
  · exact stripe2_2
  · exact stripe2_3
  · exact stripe2_4
  · exact stripe2_5
  · exact stripe2_6
  · exact stripe2_7
  · exact stripe2_8
  · exact stripe2_9
  · exact stripe2_10
  · exact stripe2_11
  · exact stripe2_12
  · exact stripe2_13
  · exact stripe2_14
  · exact stripe2_15
  · exact stripe2_16
  · exact stripe2_17
  · exact stripe2_18
  · exact stripe2_19
  · exact stripe2_20
  · exact stripe2_21
  · exact stripe2_22
  · exact stripe2_23
  · exact stripe2_24
  · exact stripe2_25
  · exact stripe2_26
  · exact stripe2_27
  · exact stripe2_28
  · exact stripe2_29
  · exact stripe2_30
  · exact stripe2_31
  · exact stripe2_32
  · exact stripe2_33
  · exact stripe2_34
  · exact stripe2_35
  · exact stripe2_36
  · exact stripe2_37
  · exact stripe2_38
  · exact stripe2_39
  · exact stripe2_40
  · exact stripe2_41
  · exact stripe2_42
  · exact stripe2_43
  · exact stripe2_44
  · exact stripe2_45
  · exact stripe2_46
  · exact stripe2_47
  · exact stripe2_48
  · exact stripe2_49
  · exact stripe2_50
  · exact stripe2_51
  · exact stripe2_52
  · exact stripe2_53
  · exact stripe2_54
  · exact stripe2_55
  · exact stripe2_56
  · exact stripe2_57
  · exact stripe2_58
  · exact stripe2_59
  · exact stripe2_60
  · exact stripe2_61
  · exact stripe2_62
  · exact stripe2_63
  · exact stripe2_64
  · exact stripe2_65
  · exact stripe2_66
  · exact stripe2_67
  · exact stripe2_68
  · exact stripe2_69
  · exact stripe2_70
  · exact stripe2_71
  · exact stripe2_72
  · exact stripe2_73
  · exact stripe2_74
  · exact stripe2_75
  · exact stripe2_76
  · exact stripe2_77
  · exact stripe2_78
  · exact stripe2_79
  · exact stripe2_80
  · exact stripe2_81
  · exact stripe2_82
  · exact stripe2_83
  · exact stripe2_84
  · exact stripe2_85
  · exact stripe2_86
  · exact stripe2_87
  · exact stripe2_88
  · exact stripe2_89
  · exact stripe2_90
  · exact stripe2_91
  · exact stripe2_92
  · exact stripe2_93
  · exact stripe2_94
  · exact stripe2_95
  · exact stripe2_96
  · exact stripe2_97
  · exact stripe2_98
  · exact stripe2_99
  · exact stripe2_100
  · exact stripe2_101
  · exact stripe2_102
  · exact stripe2_103
  · exact stripe2_104
  · exact stripe2_105
  · exact stripe2_106
  · exact stripe2_107
  · exact stripe2_108
  · exact stripe2_109
  · exact stripe2_110
  · exact stripe2_111
  · exact stripe2_112
  · exact stripe2_113
  · exact stripe2_114
  · exact stripe2_115
  · exact stripe2_116
  · exact stripe2_117
  · exact stripe2_118
  · exact stripe2_119
  · exact stripe2_120
  · exact stripe2_121
  · exact stripe2_122
  · exact stripe2_123
  · exact stripe2_124
  · exact stripe2_125
  · exact stripe2_126
  · exact stripe2_127
  · exact stripe2_128
  · exact stripe2_129
  · exact stripe2_130
  · exact stripe2_131
  · exact stripe2_132
  · exact stripe2_133
  · exact stripe2_134
  · exact stripe2_135
  · exact stripe2_136
  · exact stripe2_137
  · exact stripe2_138
  · exact stripe2_139
  · exact stripe2_140
  · exact stripe2_141
  · exact stripe2_142
  · exact stripe2_143
  · exact stripe2_144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : covers (r:=841) (m:=145) compactLayout reduced2 2 (by decide) (by decide) := by
  apply (covers_iff compactLayout shapeData2 2 (by decide : 0 < 841) (by decide : 0 < 145) Y2 Z2).mpr
  apply ReducedCoverStripes.covers_of_codes compactLayout shapeData2 2 (by decide) (by decide)
  rw [slopes_eq2,ReducedCoverStripes.active_codes_stripes]
  change (List.ofFn stripeLiteral2).flatten = (List.ofFn (ReducedCoverStripes.stripe 145 140 slopes2)).flatten
  rw [stripes_eq2]
#print axioms normalized2
#print axioms covers2

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
