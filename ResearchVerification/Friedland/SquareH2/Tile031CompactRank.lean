import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck0
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck1
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck2
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck3
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck4
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck5
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck6
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck7
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck8
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck9
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck10
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck11
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck12
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck13
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck14
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck15
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck16
import ResearchVerification.Friedland.SquareH2.Tile031CompactPackedCheck17

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile31
open Matrix ResearchVerification.Friedland.SquareH2.PackedProduct

private theorem codeRow (i : Fin 216) :
    uCode i=packNat (base 216) (fun j => (upperM i j).val) := by
  let E : Fin 18 × Fin 12 ≃ Fin 216 := finProdFinEquiv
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

private theorem productRow (i : Fin 216) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id) lowerM uCode i := by
  let E : Fin 18 × Fin 12 ≃ Fin 216 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact product_block0 k
  · exact product_block1 k
  · exact product_block2 k
  · exact product_block3 k
  · exact product_block4 k
  · exact product_block5 k
  · exact product_block6 k
  · exact product_block7 k
  · exact product_block8 k
  · exact product_block9 k
  · exact product_block10 k
  · exact product_block11 k
  · exact product_block12 k
  · exact product_block13 k
  · exact product_block14 k
  · exact product_block15 k
  · exact product_block16 k
  · exact product_block17 k

private theorem upperDiag (i : Fin 216) :
    upperM i i ≠ 0 := by
  let E : Fin 18 × Fin 12 ≃ Fin 216 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact diag_block0 k
  · exact diag_block1 k
  · exact diag_block2 k
  · exact diag_block3 k
  · exact diag_block4 k
  · exact diag_block5 k
  · exact diag_block6 k
  · exact diag_block7 k
  · exact diag_block8 k
  · exact diag_block9 k
  · exact diag_block10 k
  · exact diag_block11 k
  · exact diag_block12 k
  · exact diag_block13 k
  · exact diag_block14 k
  · exact diag_block15 k
  · exact diag_block16 k
  · exact diag_block17 k

theorem unitCheck : IsUnit ((minor d sel).map (Int.castRingHom ℂ)) :=
  ResearchVerification.Friedland.SquareH2.PackedProduct.complex_unit (minor d sel) perm lowerM upperM uCode
    codeRow productRow (TriangularProductCertificate.lower_tri lowerData)
    upperTri (TriangularProductCertificate.lower_diag lowerData) upperDiag

#print axioms unitCheck
end ResearchVerification.Friedland.SatelliteJetTemplates.Tile31
