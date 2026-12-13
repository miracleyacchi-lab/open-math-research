import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Data
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146FactorY0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146FactorZ0
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Own000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Own005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Own010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Own015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Slope000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Slope005
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Slope010
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Slope015
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe000
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe016
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe032
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe048
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe064
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe080
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe096
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe112
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe128
import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Stripe144

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

def reduced0 : ReducedData := withFactors shapeData0 Y0 Z0

private theorem ownRows0_all : ∀ j,ownRowsCondition0 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact ownRows0_chunk0
  · exact ownRows0_chunk1
  · exact ownRows0_chunk2
  · exact ownRows0_chunk3
  · exact ownRows0_chunk4
  · exact ownRows0_chunk5
  · exact ownRows0_chunk6
  · exact ownRows0_chunk7
  · exact ownRows0_chunk8
  · exact ownRows0_chunk9
  · exact ownRows0_chunk10
  · exact ownRows0_chunk11
  · exact ownRows0_chunk12
  · exact ownRows0_chunk13
  · exact ownRows0_chunk14
  · exact ownRows0_chunk15
  · exact ownRows0_chunk16
  · exact ownRows0_chunk17
  · exact ownRows0_chunk18

private theorem ownRows0 (j : Fin 146) :
    j.val < shapeData0.own.size →
      owner compactLayout (ownAt shapeData0 (by decide : 0 < 847) j) = 0 ∧
      xInt compactLayout shapeData0.factors 0 (ownAt shapeData0 (by decide : 0 < 847) j) 0 = 1 ∧
      (ownAt shapeData0 (by decide : 0 < 847) j).val=0+j.val ∧ j.val<141 := ownRows0_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : normalized compactLayout reduced0 0 847 146 (by decide) := by
  apply (normalized_iff compactLayout shapeData0 0 (by decide : 0 < 847) Y0 Z0).mpr
  intro j hj
  obtain ⟨ho,hx,he,ht⟩ := ownRows0 j hj
  refine ⟨ho,hx,?_⟩
  intro l
  have hlt : 0 ≤ (ownAt shapeData0 (by decide : 0 < 847) j).val ∧
      (ownAt shapeData0 (by decide : 0 < 847) j).val<141 := by rw [he]; omega
  have hv : (ownAt shapeData0 (by decide : 0 < 847) j).val-0=j.val := by rw [he]; omega
  have hd : (l.val=j.val) ↔ l=j := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
  constructor
  · unfold Y0
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl
  · unfold Z0
    rw [if_pos hlt,hv]
    exact if_congr hd rfl rfl

private theorem slope0_all : ∀ j,slopeCondition0 j := by
  apply ReducedIndexChunks.all_of_chunks (c := 19) (by decide) (by decide)
  intro i
  fin_cases i
  · exact slope0_chunk0
  · exact slope0_chunk1
  · exact slope0_chunk2
  · exact slope0_chunk3
  · exact slope0_chunk4
  · exact slope0_chunk5
  · exact slope0_chunk6
  · exact slope0_chunk7
  · exact slope0_chunk8
  · exact slope0_chunk9
  · exact slope0_chunk10
  · exact slope0_chunk11
  · exact slope0_chunk12
  · exact slope0_chunk13
  · exact slope0_chunk14
  · exact slope0_chunk15
  · exact slope0_chunk16
  · exact slope0_chunk17
  · exact slope0_chunk18

private theorem slopes_eq0 : slope compactLayout shapeData0 0 (by decide : 0 < 847) = slopes0 := by
  funext j
  exact slope0_all j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stripes_eq0 : stripeLiteral0 = ReducedCoverStripes.stripe 146 141 slopes0 := by
  funext j
  fin_cases j
  · exact stripe0_0
  · exact stripe0_1
  · exact stripe0_2
  · exact stripe0_3
  · exact stripe0_4
  · exact stripe0_5
  · exact stripe0_6
  · exact stripe0_7
  · exact stripe0_8
  · exact stripe0_9
  · exact stripe0_10
  · exact stripe0_11
  · exact stripe0_12
  · exact stripe0_13
  · exact stripe0_14
  · exact stripe0_15
  · exact stripe0_16
  · exact stripe0_17
  · exact stripe0_18
  · exact stripe0_19
  · exact stripe0_20
  · exact stripe0_21
  · exact stripe0_22
  · exact stripe0_23
  · exact stripe0_24
  · exact stripe0_25
  · exact stripe0_26
  · exact stripe0_27
  · exact stripe0_28
  · exact stripe0_29
  · exact stripe0_30
  · exact stripe0_31
  · exact stripe0_32
  · exact stripe0_33
  · exact stripe0_34
  · exact stripe0_35
  · exact stripe0_36
  · exact stripe0_37
  · exact stripe0_38
  · exact stripe0_39
  · exact stripe0_40
  · exact stripe0_41
  · exact stripe0_42
  · exact stripe0_43
  · exact stripe0_44
  · exact stripe0_45
  · exact stripe0_46
  · exact stripe0_47
  · exact stripe0_48
  · exact stripe0_49
  · exact stripe0_50
  · exact stripe0_51
  · exact stripe0_52
  · exact stripe0_53
  · exact stripe0_54
  · exact stripe0_55
  · exact stripe0_56
  · exact stripe0_57
  · exact stripe0_58
  · exact stripe0_59
  · exact stripe0_60
  · exact stripe0_61
  · exact stripe0_62
  · exact stripe0_63
  · exact stripe0_64
  · exact stripe0_65
  · exact stripe0_66
  · exact stripe0_67
  · exact stripe0_68
  · exact stripe0_69
  · exact stripe0_70
  · exact stripe0_71
  · exact stripe0_72
  · exact stripe0_73
  · exact stripe0_74
  · exact stripe0_75
  · exact stripe0_76
  · exact stripe0_77
  · exact stripe0_78
  · exact stripe0_79
  · exact stripe0_80
  · exact stripe0_81
  · exact stripe0_82
  · exact stripe0_83
  · exact stripe0_84
  · exact stripe0_85
  · exact stripe0_86
  · exact stripe0_87
  · exact stripe0_88
  · exact stripe0_89
  · exact stripe0_90
  · exact stripe0_91
  · exact stripe0_92
  · exact stripe0_93
  · exact stripe0_94
  · exact stripe0_95
  · exact stripe0_96
  · exact stripe0_97
  · exact stripe0_98
  · exact stripe0_99
  · exact stripe0_100
  · exact stripe0_101
  · exact stripe0_102
  · exact stripe0_103
  · exact stripe0_104
  · exact stripe0_105
  · exact stripe0_106
  · exact stripe0_107
  · exact stripe0_108
  · exact stripe0_109
  · exact stripe0_110
  · exact stripe0_111
  · exact stripe0_112
  · exact stripe0_113
  · exact stripe0_114
  · exact stripe0_115
  · exact stripe0_116
  · exact stripe0_117
  · exact stripe0_118
  · exact stripe0_119
  · exact stripe0_120
  · exact stripe0_121
  · exact stripe0_122
  · exact stripe0_123
  · exact stripe0_124
  · exact stripe0_125
  · exact stripe0_126
  · exact stripe0_127
  · exact stripe0_128
  · exact stripe0_129
  · exact stripe0_130
  · exact stripe0_131
  · exact stripe0_132
  · exact stripe0_133
  · exact stripe0_134
  · exact stripe0_135
  · exact stripe0_136
  · exact stripe0_137
  · exact stripe0_138
  · exact stripe0_139
  · exact stripe0_140
  · exact stripe0_141
  · exact stripe0_142
  · exact stripe0_143
  · exact stripe0_144
  · exact stripe0_145

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : covers (r:=847) (m:=146) compactLayout reduced0 0 (by decide) (by decide) := by
  apply (covers_iff compactLayout shapeData0 0 (by decide : 0 < 847) (by decide : 0 < 146) Y0 Z0).mpr
  apply ReducedCoverStripes.covers_of_codes compactLayout shapeData0 0 (by decide) (by decide)
  rw [slopes_eq0,ReducedCoverStripes.active_codes_stripes]
  change (List.ofFn stripeLiteral0).flatten = (List.ofFn (ReducedCoverStripes.stripe 146 141 slopes0)).flatten
  rw [stripes_eq0]
#print axioms normalized0
#print axioms covers0

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
