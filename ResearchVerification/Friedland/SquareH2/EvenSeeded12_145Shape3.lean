import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Data
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145FactorY3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145FactorZ3
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Own000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Own005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Own010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Own015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Slope000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Slope005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Slope010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Slope015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe016
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe032
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe048
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe064
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe080
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe096
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe112
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe128
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Stripe144

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

def reduced3 : ReducedData := withFactors shapeData3 Y3 Z3

private theorem ownRows3_all : ∀ j,ownRowsCondition3 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact ownRows3_chunk0
  · exact ownRows3_chunk1
  · exact ownRows3_chunk2
  · exact ownRows3_chunk3
  · exact ownRows3_chunk4
  · exact ownRows3_chunk5
  · exact ownRows3_chunk6
  · exact ownRows3_chunk7
  · exact ownRows3_chunk8
  · exact ownRows3_chunk9
  · exact ownRows3_chunk10
  · exact ownRows3_chunk11
  · exact ownRows3_chunk12
  · exact ownRows3_chunk13
  · exact ownRows3_chunk14
  · exact ownRows3_chunk15
  · exact ownRows3_chunk16
  · exact ownRows3_chunk17
  · exact ownRows3_chunk18

private theorem ownRows3 (j : Fin 145) :
    j.val < shapeData3.own.size →
      owner compactLayout (ownAt shapeData3 (by decide : 0 < 841) j) = 3 ∧
      xInt compactLayout shapeData3.factors 3 (ownAt shapeData3 (by decide : 0 < 841) j) 0 = 1 ∧
      (ownAt shapeData3 (by decide : 0 < 841) j).val=420+j.val ∧ j.val<140 := ownRows3_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : normalized compactLayout reduced3 3 841 145 (by decide) := by
  apply (normalized_iff compactLayout shapeData3 3 (by decide : 0 < 841) Y3 Z3).mpr
  intro j hj
  obtain ⟨ho,hx,he,ht⟩ := ownRows3 j hj
  refine ⟨ho,hx,?_⟩
  intro l
  have hlt : 420 ≤ (ownAt shapeData3 (by decide : 0 < 841) j).val ∧
      (ownAt shapeData3 (by decide : 0 < 841) j).val<560 := by rw [he]; omega
  have hv : (ownAt shapeData3 (by decide : 0 < 841) j).val-420=j.val := by rw [he]; omega
  have hd : (l.val=j.val) ↔ l=j := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  constructor
  · unfold Y3
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl
  · unfold Z3
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl

private theorem slope3_all : ∀ j,slopeCondition3 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact slope3_chunk0
  · exact slope3_chunk1
  · exact slope3_chunk2
  · exact slope3_chunk3
  · exact slope3_chunk4
  · exact slope3_chunk5
  · exact slope3_chunk6
  · exact slope3_chunk7
  · exact slope3_chunk8
  · exact slope3_chunk9
  · exact slope3_chunk10
  · exact slope3_chunk11
  · exact slope3_chunk12
  · exact slope3_chunk13
  · exact slope3_chunk14
  · exact slope3_chunk15
  · exact slope3_chunk16
  · exact slope3_chunk17
  · exact slope3_chunk18

private theorem slopes_eq3 : slope compactLayout shapeData3 3 (by decide : 0 < 841) = slopes3 := by
  funext j
  exact slope3_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stripes_eq3 : stripeLiteral3 = ReducedCoverStripes.stripe 145 140 slopes3 := by
  funext j
  fin_cases j
  · exact stripe3_0
  · exact stripe3_1
  · exact stripe3_2
  · exact stripe3_3
  · exact stripe3_4
  · exact stripe3_5
  · exact stripe3_6
  · exact stripe3_7
  · exact stripe3_8
  · exact stripe3_9
  · exact stripe3_10
  · exact stripe3_11
  · exact stripe3_12
  · exact stripe3_13
  · exact stripe3_14
  · exact stripe3_15
  · exact stripe3_16
  · exact stripe3_17
  · exact stripe3_18
  · exact stripe3_19
  · exact stripe3_20
  · exact stripe3_21
  · exact stripe3_22
  · exact stripe3_23
  · exact stripe3_24
  · exact stripe3_25
  · exact stripe3_26
  · exact stripe3_27
  · exact stripe3_28
  · exact stripe3_29
  · exact stripe3_30
  · exact stripe3_31
  · exact stripe3_32
  · exact stripe3_33
  · exact stripe3_34
  · exact stripe3_35
  · exact stripe3_36
  · exact stripe3_37
  · exact stripe3_38
  · exact stripe3_39
  · exact stripe3_40
  · exact stripe3_41
  · exact stripe3_42
  · exact stripe3_43
  · exact stripe3_44
  · exact stripe3_45
  · exact stripe3_46
  · exact stripe3_47
  · exact stripe3_48
  · exact stripe3_49
  · exact stripe3_50
  · exact stripe3_51
  · exact stripe3_52
  · exact stripe3_53
  · exact stripe3_54
  · exact stripe3_55
  · exact stripe3_56
  · exact stripe3_57
  · exact stripe3_58
  · exact stripe3_59
  · exact stripe3_60
  · exact stripe3_61
  · exact stripe3_62
  · exact stripe3_63
  · exact stripe3_64
  · exact stripe3_65
  · exact stripe3_66
  · exact stripe3_67
  · exact stripe3_68
  · exact stripe3_69
  · exact stripe3_70
  · exact stripe3_71
  · exact stripe3_72
  · exact stripe3_73
  · exact stripe3_74
  · exact stripe3_75
  · exact stripe3_76
  · exact stripe3_77
  · exact stripe3_78
  · exact stripe3_79
  · exact stripe3_80
  · exact stripe3_81
  · exact stripe3_82
  · exact stripe3_83
  · exact stripe3_84
  · exact stripe3_85
  · exact stripe3_86
  · exact stripe3_87
  · exact stripe3_88
  · exact stripe3_89
  · exact stripe3_90
  · exact stripe3_91
  · exact stripe3_92
  · exact stripe3_93
  · exact stripe3_94
  · exact stripe3_95
  · exact stripe3_96
  · exact stripe3_97
  · exact stripe3_98
  · exact stripe3_99
  · exact stripe3_100
  · exact stripe3_101
  · exact stripe3_102
  · exact stripe3_103
  · exact stripe3_104
  · exact stripe3_105
  · exact stripe3_106
  · exact stripe3_107
  · exact stripe3_108
  · exact stripe3_109
  · exact stripe3_110
  · exact stripe3_111
  · exact stripe3_112
  · exact stripe3_113
  · exact stripe3_114
  · exact stripe3_115
  · exact stripe3_116
  · exact stripe3_117
  · exact stripe3_118
  · exact stripe3_119
  · exact stripe3_120
  · exact stripe3_121
  · exact stripe3_122
  · exact stripe3_123
  · exact stripe3_124
  · exact stripe3_125
  · exact stripe3_126
  · exact stripe3_127
  · exact stripe3_128
  · exact stripe3_129
  · exact stripe3_130
  · exact stripe3_131
  · exact stripe3_132
  · exact stripe3_133
  · exact stripe3_134
  · exact stripe3_135
  · exact stripe3_136
  · exact stripe3_137
  · exact stripe3_138
  · exact stripe3_139
  · exact stripe3_140
  · exact stripe3_141
  · exact stripe3_142
  · exact stripe3_143
  · exact stripe3_144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : covers (r:=841) (m:=145) compactLayout reduced3 3 (by decide) (by decide) := by
  apply (covers_iff compactLayout shapeData3 3 (by decide : 0 < 841) (by decide : 0 < 145) Y3 Z3).mpr
  apply ReducedCoverStripes.covers_of_codes compactLayout shapeData3 3 (by decide) (by decide)
  rw [slopes_eq3,ReducedCoverStripes.active_codes_stripes]
  change (List.ofFn stripeLiteral3).flatten = (List.ofFn (ReducedCoverStripes.stripe 145 140 slopes3)).flatten
  rw [stripes_eq3]
#print axioms normalized3
#print axioms covers3

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
