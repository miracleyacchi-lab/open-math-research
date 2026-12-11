import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck0
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck1
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck2
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck3
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck4
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck5
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck6
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck7
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck8
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck9
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck10
import ResearchVerification.Friedland.SquareH2.Tile030CompactPackedCheck11

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile30
open Matrix ResearchVerification.Friedland.SquareH2.PackedProduct

private theorem codeRow (i : Fin 192) :
    uCode i=packNat (base 192) (fun j => (upperM i j).val) := by
  let E : Fin 12 × Fin 16 ≃ Fin 192 := finProdFinEquiv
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

private theorem productRow (i : Fin 192) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id) lowerM uCode i := by
  let E : Fin 12 × Fin 16 ≃ Fin 192 := finProdFinEquiv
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

private theorem upperDiag (i : Fin 192) :
    upperM i i ≠ 0 := by
  let E : Fin 12 × Fin 16 ≃ Fin 192 := finProdFinEquiv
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

theorem unitCheck : IsUnit ((minor d sel).map (Int.castRingHom ℂ)) :=
  ResearchVerification.Friedland.SquareH2.PackedProduct.complex_unit (minor d sel) perm lowerM upperM uCode
    codeRow productRow (TriangularProductCertificate.lower_tri lowerData)
    upperTri (TriangularProductCertificate.lower_diag lowerData) upperDiag

#print axioms unitCheck
end ResearchVerification.Friedland.SatelliteJetTemplates.Tile30
