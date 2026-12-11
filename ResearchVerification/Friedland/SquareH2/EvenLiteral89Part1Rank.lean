import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck0
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck1
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck2
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck3
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck4
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck5
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck6
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck7
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck8
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck9
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck10
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck11
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck12
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck13
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck14
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck15
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck16
import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1PackedCheck17

namespace ResearchVerification.Friedland.SquareH2.EvenLiteral89.Part1
open Matrix PackedRectangular1009
open EvenLiteralCertificate

theorem codeOK (i : Fin 162) :
    code i=PackedProduct.packNat (base 162) (fun j => ((A.map (Int.castRingHom (ZMod 1009))) i j).val) := by
  let E : Fin 18 × Fin 9 ≃ Fin 162 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact code_block0 k
  · exact code_block1 k
  · exact code_block2 k
  · exact code_block3 k
  · exact code_block4 k
  · exact code_block5 k
  · exact code_block6 k
  · exact code_block7 k
  · exact code_block8 k
  · exact code_block9 k
  · exact code_block10 k
  · exact code_block11 k
  · exact code_block12 k
  · exact code_block13 k
  · exact code_block14 k
  · exact code_block15 k
  · exact code_block16 k
  · exact code_block17 k

theorem prodOK (i : Fin 162) :
    rowCheck (1 : Matrix (Fin 162) (Fin 162) (ZMod 1009)) V code i := by
  let E : Fin 18 × Fin 9 ≃ Fin 162 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact prod_block0 k
  · exact prod_block1 k
  · exact prod_block2 k
  · exact prod_block3 k
  · exact prod_block4 k
  · exact prod_block5 k
  · exact prod_block6 k
  · exact prod_block7 k
  · exact prod_block8 k
  · exact prod_block9 k
  · exact prod_block10 k
  · exact prod_block11 k
  · exact prod_block12 k
  · exact prod_block13 k
  · exact prod_block14 k
  · exact prod_block15 k
  · exact prod_block16 k
  · exact prod_block17 k

theorem unit : IsUnit (A.map (Int.castRingHom ℂ)) :=
  PackedSquareUnit1009.unit_of_rows A V code codeOK prodOK

#print axioms unit
end ResearchVerification.Friedland.SquareH2.EvenLiteral89.Part1
