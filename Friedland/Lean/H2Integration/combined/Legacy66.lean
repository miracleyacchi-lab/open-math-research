import LegacyTable
import ReuseOddLiteralSeeded23_26
import ReuseOddLiteralSeeded21_23
import ReuseOddLiteralSeeded23_24
import ReuseOddLiteralSeeded21_26
import ReuseEvenLiteralSeeded22_25
import ReuseEvenLiteralSeeded18_26
import ReuseOddLiteralSeeded23_23
import ReuseOddLiteralSeeded15_26
import ReuseEvenLiteralSeeded20_21
import ReuseEvenLiteralSeeded18_21
import ReuseEvenLiteralSeeded18_28
import ReuseOddLiteralSeeded17_35
import ReuseOddLiteralSeeded19_23
import ReuseEvenLiteralSeeded22_26
import ReuseEvenLiteralSeeded20_20
import ReuseEvenLiteralSeeded20_34
import ReuseEvenSeeded14_22
import ReuseEvenSeeded12_71
import ReuseEvenSeeded12_45
import ReuseEvenSeeded12_46
import ReuseEvenSeeded14_21
import ReuseEvenSeeded14_23
import ReuseEvenSeeded12_70
import ReuseEvenSeeded14_26
import ReuseEvenSeeded12_33
import ReuseEvenSeeded10_76
import ReuseEvenSeeded12_25
import ReuseEvenSeeded12_26
import ReuseEvenLiteralSeeded16_20
import ReuseEvenSeeded10_36
import ReuseEvenSeeded10_77
import ReuseEvenSeeded10_37
import ReuseEvenSeeded12_146
import ReuseEvenSeeded10_24
import ReuseEvenSeeded12_34
import ReuseEvenSeeded12_145
import ReuseEvenSeeded8_34
import ReuseEvenSeeded8_33
import ReuseHeadCoreAnchor9_41
import Grid7
import ReuseHeadCoreAnchor11_23
import ReuseHeadCoreAnchor11_31
import ReuseHeadCoreAnchor11_60
import ReuseHeadCoreAnchor11_144
import ReuseHeadCoreAnchor13_24
import ReuseHeadCoreAnchor13_30
import ReuseHeadCoreAnchor13_36
import ReuseHeadCoreAnchor13_48
import ReuseHeadCoreAnchor13_83
import ReuseHeadCoreAnchor13_153
import Grid11
import ReuseHeadCoreAnchor9_28
import ReuseHeadCoreAnchor9_70
import ReuseHeadCoreAnchor11_26
import ReuseHeadCoreAnchor11_36
import ReuseHeadCoreAnchor11_45
import ReuseHeadCoreAnchor11_85
import Grid9
import ReuseHeadCoreAnchor13_23
import ReuseHeadCoreAnchor13_27
import ReuseHeadCoreAnchor13_33
import ReuseHeadCoreAnchor13_41
import ReuseHeadCoreAnchor13_55
import ReuseHeadCoreAnchor13_66
import ReuseHeadCoreAnchor13_108
import ReuseTorusAnchor13_258
namespace ResearchVerification.Friedland.SquareH2.Reuse
open SquareWidthAnchors Additional
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem verifiedCases : Cases := by
  intro i
  fin_cases i
  · exact ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_26.square
  · exact ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_23.square
  · exact ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_24.square
  · exact ResearchVerification.Friedland.SquareH2.OddLiteralSeeded21_26.square
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25.square_25
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26.square_26
  · exact ResearchVerification.Friedland.SquareH2.OddLiteralSeeded23_23.square
  · exact ResearchVerification.Friedland.SquareH2.OddLiteralSeeded15_26.square
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21.square_21
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_21.square_21
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28.square_28
  · exact ResearchVerification.Friedland.SquareH2.OddLiteralSeeded17_35.square
  · exact ResearchVerification.Friedland.SquareH2.OddLiteralSeeded19_23.square
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26.square_26
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_20.square_20
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34.square_34
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded14_22.square_22
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_71.square_71
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_45.square_45
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_46.square_46
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded14_21.square_21
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded14_23.square_23
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_70.square_70
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded14_26.square_26
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_33.square_33
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded10_76.square_76
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_25.square_25
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_26.square_26
  · exact ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20.square_20
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded10_36.square_36
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded10_77.square_77
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded10_37.square_37
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_146.square_146
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded10_24.square_24
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_34.square_34
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded12_145.square_145
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded8_34.square_34
  · exact ResearchVerification.Friedland.SquareH2.EvenSeeded8_33.square_33
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41.square
  · exact ResearchVerification.Friedland.SquareH2.GridAnchor7.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_36.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_153.square
  · exact ResearchVerification.Friedland.SquareH2.GridAnchor11.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_45.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_85.square
  · exact ResearchVerification.Friedland.SquareH2.GridAnchor9.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_27.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_41.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66.square
  · exact ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108.square
  · exact ResearchVerification.Friedland.SquareH2.TorusAnchor13_258.square
#print axioms verifiedCases
end ResearchVerification.Friedland.SquareH2.Reuse
