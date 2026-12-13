import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Data
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145FactorY4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145FactorZ4
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Own000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Own005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Own010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Own015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Slope000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Slope005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Slope010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Slope015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe016
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe032
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe048
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe064
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe080
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe096
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe112
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe128
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Stripe144

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

def reduced4 : ReducedData := withFactors shapeData4 Y4 Z4

private theorem ownRows4_all : ∀ j,ownRowsCondition4 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact ownRows4_chunk0
  · exact ownRows4_chunk1
  · exact ownRows4_chunk2
  · exact ownRows4_chunk3
  · exact ownRows4_chunk4
  · exact ownRows4_chunk5
  · exact ownRows4_chunk6
  · exact ownRows4_chunk7
  · exact ownRows4_chunk8
  · exact ownRows4_chunk9
  · exact ownRows4_chunk10
  · exact ownRows4_chunk11
  · exact ownRows4_chunk12
  · exact ownRows4_chunk13
  · exact ownRows4_chunk14
  · exact ownRows4_chunk15
  · exact ownRows4_chunk16
  · exact ownRows4_chunk17
  · exact ownRows4_chunk18

private theorem ownRows4 (j : Fin 145) :
    j.val < shapeData4.own.size →
      owner compactLayout (ownAt shapeData4 (by decide : 0 < 841) j) = 4 ∧
      xInt compactLayout shapeData4.factors 4 (ownAt shapeData4 (by decide : 0 < 841) j) 0 = 1 ∧
      (ownAt shapeData4 (by decide : 0 < 841) j).val=560+j.val ∧ j.val<140 := ownRows4_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : normalized compactLayout reduced4 4 841 145 (by decide) := by
  apply (normalized_iff compactLayout shapeData4 4 (by decide : 0 < 841) Y4 Z4).mpr
  intro j hj
  obtain ⟨ho,hx,he,ht⟩ := ownRows4 j hj
  refine ⟨ho,hx,?_⟩
  intro l
  have hlt : 560 ≤ (ownAt shapeData4 (by decide : 0 < 841) j).val ∧
      (ownAt shapeData4 (by decide : 0 < 841) j).val<700 := by rw [he]; omega
  have hv : (ownAt shapeData4 (by decide : 0 < 841) j).val-560=j.val := by rw [he]; omega
  have hd : (l.val=j.val) ↔ l=j := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  constructor
  · unfold Y4
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl
  · unfold Z4
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl

private theorem slope4_all : ∀ j,slopeCondition4 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact slope4_chunk0
  · exact slope4_chunk1
  · exact slope4_chunk2
  · exact slope4_chunk3
  · exact slope4_chunk4
  · exact slope4_chunk5
  · exact slope4_chunk6
  · exact slope4_chunk7
  · exact slope4_chunk8
  · exact slope4_chunk9
  · exact slope4_chunk10
  · exact slope4_chunk11
  · exact slope4_chunk12
  · exact slope4_chunk13
  · exact slope4_chunk14
  · exact slope4_chunk15
  · exact slope4_chunk16
  · exact slope4_chunk17
  · exact slope4_chunk18

private theorem slopes_eq4 : slope compactLayout shapeData4 4 (by decide : 0 < 841) = slopes4 := by
  funext j
  exact slope4_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stripes_eq4 : stripeLiteral4 = ReducedCoverStripes.stripe 145 140 slopes4 := by
  funext j
  fin_cases j
  · exact stripe4_0
  · exact stripe4_1
  · exact stripe4_2
  · exact stripe4_3
  · exact stripe4_4
  · exact stripe4_5
  · exact stripe4_6
  · exact stripe4_7
  · exact stripe4_8
  · exact stripe4_9
  · exact stripe4_10
  · exact stripe4_11
  · exact stripe4_12
  · exact stripe4_13
  · exact stripe4_14
  · exact stripe4_15
  · exact stripe4_16
  · exact stripe4_17
  · exact stripe4_18
  · exact stripe4_19
  · exact stripe4_20
  · exact stripe4_21
  · exact stripe4_22
  · exact stripe4_23
  · exact stripe4_24
  · exact stripe4_25
  · exact stripe4_26
  · exact stripe4_27
  · exact stripe4_28
  · exact stripe4_29
  · exact stripe4_30
  · exact stripe4_31
  · exact stripe4_32
  · exact stripe4_33
  · exact stripe4_34
  · exact stripe4_35
  · exact stripe4_36
  · exact stripe4_37
  · exact stripe4_38
  · exact stripe4_39
  · exact stripe4_40
  · exact stripe4_41
  · exact stripe4_42
  · exact stripe4_43
  · exact stripe4_44
  · exact stripe4_45
  · exact stripe4_46
  · exact stripe4_47
  · exact stripe4_48
  · exact stripe4_49
  · exact stripe4_50
  · exact stripe4_51
  · exact stripe4_52
  · exact stripe4_53
  · exact stripe4_54
  · exact stripe4_55
  · exact stripe4_56
  · exact stripe4_57
  · exact stripe4_58
  · exact stripe4_59
  · exact stripe4_60
  · exact stripe4_61
  · exact stripe4_62
  · exact stripe4_63
  · exact stripe4_64
  · exact stripe4_65
  · exact stripe4_66
  · exact stripe4_67
  · exact stripe4_68
  · exact stripe4_69
  · exact stripe4_70
  · exact stripe4_71
  · exact stripe4_72
  · exact stripe4_73
  · exact stripe4_74
  · exact stripe4_75
  · exact stripe4_76
  · exact stripe4_77
  · exact stripe4_78
  · exact stripe4_79
  · exact stripe4_80
  · exact stripe4_81
  · exact stripe4_82
  · exact stripe4_83
  · exact stripe4_84
  · exact stripe4_85
  · exact stripe4_86
  · exact stripe4_87
  · exact stripe4_88
  · exact stripe4_89
  · exact stripe4_90
  · exact stripe4_91
  · exact stripe4_92
  · exact stripe4_93
  · exact stripe4_94
  · exact stripe4_95
  · exact stripe4_96
  · exact stripe4_97
  · exact stripe4_98
  · exact stripe4_99
  · exact stripe4_100
  · exact stripe4_101
  · exact stripe4_102
  · exact stripe4_103
  · exact stripe4_104
  · exact stripe4_105
  · exact stripe4_106
  · exact stripe4_107
  · exact stripe4_108
  · exact stripe4_109
  · exact stripe4_110
  · exact stripe4_111
  · exact stripe4_112
  · exact stripe4_113
  · exact stripe4_114
  · exact stripe4_115
  · exact stripe4_116
  · exact stripe4_117
  · exact stripe4_118
  · exact stripe4_119
  · exact stripe4_120
  · exact stripe4_121
  · exact stripe4_122
  · exact stripe4_123
  · exact stripe4_124
  · exact stripe4_125
  · exact stripe4_126
  · exact stripe4_127
  · exact stripe4_128
  · exact stripe4_129
  · exact stripe4_130
  · exact stripe4_131
  · exact stripe4_132
  · exact stripe4_133
  · exact stripe4_134
  · exact stripe4_135
  · exact stripe4_136
  · exact stripe4_137
  · exact stripe4_138
  · exact stripe4_139
  · exact stripe4_140
  · exact stripe4_141
  · exact stripe4_142
  · exact stripe4_143
  · exact stripe4_144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : covers (r:=841) (m:=145) compactLayout reduced4 4 (by decide) (by decide) := by
  apply (covers_iff compactLayout shapeData4 4 (by decide : 0 < 841) (by decide : 0 < 145) Y4 Z4).mpr
  apply ReducedCoverStripes.covers_of_codes compactLayout shapeData4 4 (by decide) (by decide)
  rw [slopes_eq4,ReducedCoverStripes.active_codes_stripes]
  change (List.ofFn stripeLiteral4).flatten = (List.ofFn (ReducedCoverStripes.stripe 145 140 slopes4)).flatten
  rw [stripes_eq4]
#print axioms normalized4
#print axioms covers4

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
