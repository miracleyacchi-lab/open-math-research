import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Data
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145FactorY5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145FactorZ5
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Own000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Own005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Own010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Own015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Slope000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Slope005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Slope010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Slope015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe016
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe032
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe048
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe064
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe080
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe096
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe112
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe128
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Stripe144

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

def reduced5 : ReducedData := withFactors shapeData5 Y5 Z5

private theorem ownRows5_all : ∀ j,ownRowsCondition5 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact ownRows5_chunk0
  · exact ownRows5_chunk1
  · exact ownRows5_chunk2
  · exact ownRows5_chunk3
  · exact ownRows5_chunk4
  · exact ownRows5_chunk5
  · exact ownRows5_chunk6
  · exact ownRows5_chunk7
  · exact ownRows5_chunk8
  · exact ownRows5_chunk9
  · exact ownRows5_chunk10
  · exact ownRows5_chunk11
  · exact ownRows5_chunk12
  · exact ownRows5_chunk13
  · exact ownRows5_chunk14
  · exact ownRows5_chunk15
  · exact ownRows5_chunk16
  · exact ownRows5_chunk17
  · exact ownRows5_chunk18

private theorem ownRows5 (j : Fin 145) :
    j.val < shapeData5.own.size →
      owner compactLayout (ownAt shapeData5 (by decide : 0 < 841) j) = 5 ∧
      xInt compactLayout shapeData5.factors 5 (ownAt shapeData5 (by decide : 0 < 841) j) 0 = 1 ∧
      (ownAt shapeData5 (by decide : 0 < 841) j).val=700+j.val ∧ j.val<141 := ownRows5_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized5 : normalized compactLayout reduced5 5 841 145 (by decide) := by
  apply (normalized_iff compactLayout shapeData5 5 (by decide : 0 < 841) Y5 Z5).mpr
  intro j hj
  obtain ⟨ho,hx,he,ht⟩ := ownRows5 j hj
  refine ⟨ho,hx,?_⟩
  intro l
  have hlt : 700 ≤ (ownAt shapeData5 (by decide : 0 < 841) j).val ∧
      (ownAt shapeData5 (by decide : 0 < 841) j).val<841 := by rw [he]; omega
  have hv : (ownAt shapeData5 (by decide : 0 < 841) j).val-700=j.val := by rw [he]; omega
  have hd : (l.val=j.val) ↔ l=j := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  constructor
  · unfold Y5
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl
  · unfold Z5
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl

private theorem slope5_all : ∀ j,slopeCondition5 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact slope5_chunk0
  · exact slope5_chunk1
  · exact slope5_chunk2
  · exact slope5_chunk3
  · exact slope5_chunk4
  · exact slope5_chunk5
  · exact slope5_chunk6
  · exact slope5_chunk7
  · exact slope5_chunk8
  · exact slope5_chunk9
  · exact slope5_chunk10
  · exact slope5_chunk11
  · exact slope5_chunk12
  · exact slope5_chunk13
  · exact slope5_chunk14
  · exact slope5_chunk15
  · exact slope5_chunk16
  · exact slope5_chunk17
  · exact slope5_chunk18

private theorem slopes_eq5 : slope compactLayout shapeData5 5 (by decide : 0 < 841) = slopes5 := by
  funext j
  exact slope5_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stripes_eq5 : stripeLiteral5 = ReducedCoverStripes.stripe 145 141 slopes5 := by
  funext j
  fin_cases j
  · exact stripe5_0
  · exact stripe5_1
  · exact stripe5_2
  · exact stripe5_3
  · exact stripe5_4
  · exact stripe5_5
  · exact stripe5_6
  · exact stripe5_7
  · exact stripe5_8
  · exact stripe5_9
  · exact stripe5_10
  · exact stripe5_11
  · exact stripe5_12
  · exact stripe5_13
  · exact stripe5_14
  · exact stripe5_15
  · exact stripe5_16
  · exact stripe5_17
  · exact stripe5_18
  · exact stripe5_19
  · exact stripe5_20
  · exact stripe5_21
  · exact stripe5_22
  · exact stripe5_23
  · exact stripe5_24
  · exact stripe5_25
  · exact stripe5_26
  · exact stripe5_27
  · exact stripe5_28
  · exact stripe5_29
  · exact stripe5_30
  · exact stripe5_31
  · exact stripe5_32
  · exact stripe5_33
  · exact stripe5_34
  · exact stripe5_35
  · exact stripe5_36
  · exact stripe5_37
  · exact stripe5_38
  · exact stripe5_39
  · exact stripe5_40
  · exact stripe5_41
  · exact stripe5_42
  · exact stripe5_43
  · exact stripe5_44
  · exact stripe5_45
  · exact stripe5_46
  · exact stripe5_47
  · exact stripe5_48
  · exact stripe5_49
  · exact stripe5_50
  · exact stripe5_51
  · exact stripe5_52
  · exact stripe5_53
  · exact stripe5_54
  · exact stripe5_55
  · exact stripe5_56
  · exact stripe5_57
  · exact stripe5_58
  · exact stripe5_59
  · exact stripe5_60
  · exact stripe5_61
  · exact stripe5_62
  · exact stripe5_63
  · exact stripe5_64
  · exact stripe5_65
  · exact stripe5_66
  · exact stripe5_67
  · exact stripe5_68
  · exact stripe5_69
  · exact stripe5_70
  · exact stripe5_71
  · exact stripe5_72
  · exact stripe5_73
  · exact stripe5_74
  · exact stripe5_75
  · exact stripe5_76
  · exact stripe5_77
  · exact stripe5_78
  · exact stripe5_79
  · exact stripe5_80
  · exact stripe5_81
  · exact stripe5_82
  · exact stripe5_83
  · exact stripe5_84
  · exact stripe5_85
  · exact stripe5_86
  · exact stripe5_87
  · exact stripe5_88
  · exact stripe5_89
  · exact stripe5_90
  · exact stripe5_91
  · exact stripe5_92
  · exact stripe5_93
  · exact stripe5_94
  · exact stripe5_95
  · exact stripe5_96
  · exact stripe5_97
  · exact stripe5_98
  · exact stripe5_99
  · exact stripe5_100
  · exact stripe5_101
  · exact stripe5_102
  · exact stripe5_103
  · exact stripe5_104
  · exact stripe5_105
  · exact stripe5_106
  · exact stripe5_107
  · exact stripe5_108
  · exact stripe5_109
  · exact stripe5_110
  · exact stripe5_111
  · exact stripe5_112
  · exact stripe5_113
  · exact stripe5_114
  · exact stripe5_115
  · exact stripe5_116
  · exact stripe5_117
  · exact stripe5_118
  · exact stripe5_119
  · exact stripe5_120
  · exact stripe5_121
  · exact stripe5_122
  · exact stripe5_123
  · exact stripe5_124
  · exact stripe5_125
  · exact stripe5_126
  · exact stripe5_127
  · exact stripe5_128
  · exact stripe5_129
  · exact stripe5_130
  · exact stripe5_131
  · exact stripe5_132
  · exact stripe5_133
  · exact stripe5_134
  · exact stripe5_135
  · exact stripe5_136
  · exact stripe5_137
  · exact stripe5_138
  · exact stripe5_139
  · exact stripe5_140
  · exact stripe5_141
  · exact stripe5_142
  · exact stripe5_143
  · exact stripe5_144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers5 : covers (r:=841) (m:=145) compactLayout reduced5 5 (by decide) (by decide) := by
  apply (covers_iff compactLayout shapeData5 5 (by decide : 0 < 841) (by decide : 0 < 145) Y5 Z5).mpr
  apply ReducedCoverStripes.covers_of_codes compactLayout shapeData5 5 (by decide) (by decide)
  rw [slopes_eq5,ReducedCoverStripes.active_codes_stripes]
  change (List.ofFn stripeLiteral5).flatten = (List.ofFn (ReducedCoverStripes.stripe 145 141 slopes5)).flatten
  rw [stripes_eq5]
#print axioms normalized5
#print axioms covers5

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
