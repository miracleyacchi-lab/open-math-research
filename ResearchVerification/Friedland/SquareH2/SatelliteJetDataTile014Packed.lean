import ResearchVerification.Friedland.SquareH2.Tile014PackedBlock0
import ResearchVerification.Friedland.SquareH2.Tile014PackedBlock1
import ResearchVerification.Friedland.SquareH2.Tile014PackedBlock2

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile14

open ResearchVerification.Friedland.SquareH2.PackedProduct

private theorem codeRow (i : Fin 144) :
    uCode i=packNat (base 144) (fun j => (upperM i j).val) := by
  let e : Fin 3 × Fin 48 ≃ Fin 144 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := e.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact code_block0 k
  · exact code_block1 k
  · exact code_block2 k

private theorem productRow (i : Fin 144) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode i := by
  let e : Fin 3 × Fin 48 ≃ Fin 144 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := e.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact product_block0 k
  · exact product_block1 k
  · exact product_block2 k

private theorem unitCheck : IsUnit ((minor d sel).map (Int.castRingHom ℂ)) :=
  ResearchVerification.Friedland.SquareH2.PackedProduct.complex_unit (minor d sel) perm lowerM upperM uCode
    codeRow productRow (TriangularProductCertificate.lower_tri lowerData)
    upperTri (TriangularProductCertificate.lower_diag lowerData) upperDiag

theorem verified : ∃ d : Data 4 4 1 2 0 13, ∃ sel : Fin 144 → Aug 4 4 1 2 0 13,
    Verified d sel 102 0 :=
  ⟨d,sel,checked_of_unit d sel 102 0 supports stages depZero unitCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile14
