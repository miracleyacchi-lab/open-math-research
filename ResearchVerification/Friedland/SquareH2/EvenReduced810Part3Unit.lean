import ResearchVerification.Friedland.SquareH2.EvenReduced810Part3Check0
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part3Check1
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part3Check2
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part3Check3
import ResearchVerification.Friedland.SquareH2.EvenReduced810Part3Check4

namespace ResearchVerification.Friedland.SquareH2.EvenReduced810.Part3
open Matrix PackedRectangular1009

theorem codeOK (i : Fin 40) : code i=PackedProduct.packNat (base 40)
    (fun j => ((A.map (Int.castRingHom (ZMod 1009))) i j).val) := by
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

theorem prodOK (i : Fin 40) : rowCheck (1 : Matrix (Fin 40) (Fin 40) (ZMod 1009)) V code i := by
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

theorem unit : IsUnit (A.map (Int.castRingHom ℂ)) :=
  PackedSquareUnit1009.unit_of_rows A V code codeOK prodOK

#print axioms unit
end ResearchVerification.Friedland.SquareH2.EvenReduced810.Part3
