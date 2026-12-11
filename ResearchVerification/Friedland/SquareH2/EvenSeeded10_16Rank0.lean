import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck0
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck1
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck2
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck3
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck4
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck5
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck6
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck7
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck8
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck9
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck10
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck11
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck12
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck13
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck14
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0PackedCheck15

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
open Matrix PackedRectangular1009
open EvenSeededReduced EvenReducedCertificate

theorem codeOK (i : Fin 128) : code i=PackedProduct.packNat (base 128) (fun j => ((A.map (Int.castRingHom (ZMod 1009))) i j).val) := by
  fin_cases i
  · exact code0
  · exact code1
  · exact code2
  · exact code3
  · exact code4
  · exact code5
  · exact code6
  · exact code7
  · exact code8
  · exact code9
  · exact code10
  · exact code11
  · exact code12
  · exact code13
  · exact code14
  · exact code15
  · exact code16
  · exact code17
  · exact code18
  · exact code19
  · exact code20
  · exact code21
  · exact code22
  · exact code23
  · exact code24
  · exact code25
  · exact code26
  · exact code27
  · exact code28
  · exact code29
  · exact code30
  · exact code31
  · exact code32
  · exact code33
  · exact code34
  · exact code35
  · exact code36
  · exact code37
  · exact code38
  · exact code39
  · exact code40
  · exact code41
  · exact code42
  · exact code43
  · exact code44
  · exact code45
  · exact code46
  · exact code47
  · exact code48
  · exact code49
  · exact code50
  · exact code51
  · exact code52
  · exact code53
  · exact code54
  · exact code55
  · exact code56
  · exact code57
  · exact code58
  · exact code59
  · exact code60
  · exact code61
  · exact code62
  · exact code63
  · exact code64
  · exact code65
  · exact code66
  · exact code67
  · exact code68
  · exact code69
  · exact code70
  · exact code71
  · exact code72
  · exact code73
  · exact code74
  · exact code75
  · exact code76
  · exact code77
  · exact code78
  · exact code79
  · exact code80
  · exact code81
  · exact code82
  · exact code83
  · exact code84
  · exact code85
  · exact code86
  · exact code87
  · exact code88
  · exact code89
  · exact code90
  · exact code91
  · exact code92
  · exact code93
  · exact code94
  · exact code95
  · exact code96
  · exact code97
  · exact code98
  · exact code99
  · exact code100
  · exact code101
  · exact code102
  · exact code103
  · exact code104
  · exact code105
  · exact code106
  · exact code107
  · exact code108
  · exact code109
  · exact code110
  · exact code111
  · exact code112
  · exact code113
  · exact code114
  · exact code115
  · exact code116
  · exact code117
  · exact code118
  · exact code119
  · exact code120
  · exact code121
  · exact code122
  · exact code123
  · exact code124
  · exact code125
  · exact code126
  · exact code127

theorem prodOK (i : Fin 128) : rowCheck (1 : Matrix (Fin 128) (Fin 128) (ZMod 1009)) V code i := by
  fin_cases i
  · exact prod0
  · exact prod1
  · exact prod2
  · exact prod3
  · exact prod4
  · exact prod5
  · exact prod6
  · exact prod7
  · exact prod8
  · exact prod9
  · exact prod10
  · exact prod11
  · exact prod12
  · exact prod13
  · exact prod14
  · exact prod15
  · exact prod16
  · exact prod17
  · exact prod18
  · exact prod19
  · exact prod20
  · exact prod21
  · exact prod22
  · exact prod23
  · exact prod24
  · exact prod25
  · exact prod26
  · exact prod27
  · exact prod28
  · exact prod29
  · exact prod30
  · exact prod31
  · exact prod32
  · exact prod33
  · exact prod34
  · exact prod35
  · exact prod36
  · exact prod37
  · exact prod38
  · exact prod39
  · exact prod40
  · exact prod41
  · exact prod42
  · exact prod43
  · exact prod44
  · exact prod45
  · exact prod46
  · exact prod47
  · exact prod48
  · exact prod49
  · exact prod50
  · exact prod51
  · exact prod52
  · exact prod53
  · exact prod54
  · exact prod55
  · exact prod56
  · exact prod57
  · exact prod58
  · exact prod59
  · exact prod60
  · exact prod61
  · exact prod62
  · exact prod63
  · exact prod64
  · exact prod65
  · exact prod66
  · exact prod67
  · exact prod68
  · exact prod69
  · exact prod70
  · exact prod71
  · exact prod72
  · exact prod73
  · exact prod74
  · exact prod75
  · exact prod76
  · exact prod77
  · exact prod78
  · exact prod79
  · exact prod80
  · exact prod81
  · exact prod82
  · exact prod83
  · exact prod84
  · exact prod85
  · exact prod86
  · exact prod87
  · exact prod88
  · exact prod89
  · exact prod90
  · exact prod91
  · exact prod92
  · exact prod93
  · exact prod94
  · exact prod95
  · exact prod96
  · exact prod97
  · exact prod98
  · exact prod99
  · exact prod100
  · exact prod101
  · exact prod102
  · exact prod103
  · exact prod104
  · exact prod105
  · exact prod106
  · exact prod107
  · exact prod108
  · exact prod109
  · exact prod110
  · exact prod111
  · exact prod112
  · exact prod113
  · exact prod114
  · exact prod115
  · exact prod116
  · exact prod117
  · exact prod118
  · exact prod119
  · exact prod120
  · exact prod121
  · exact prod122
  · exact prod123
  · exact prod124
  · exact prod125
  · exact prod126
  · exact prod127

theorem unit : IsUnit (A.map (Int.castRingHom ℂ)) :=
  PackedSquareUnit1009.unit_of_rows A V code codeOK prodOK

#print axioms unit
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part0
