import ResearchVerification.Friedland.SquareH2.Tile021PackedBlock0
import ResearchVerification.Friedland.SquareH2.Tile021PackedBlock1
import ResearchVerification.Friedland.SquareH2.Tile021PackedBlock2

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile21

open ResearchVerification.Friedland.SquareH2.PackedProduct

private theorem codeRow (i : Fin 147) :
    uCode i=packNat (base 147) (fun j => (upperM i j).val) := by
  let e : Fin 3 × Fin 49 ≃ Fin 147 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := e.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact code_block0 k
  · exact code_block1 k
  · exact code_block2 k

private theorem productRow (i : Fin 147) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode i := by
  let e : Fin 3 × Fin 49 ≃ Fin 147 := finProdFinEquiv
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

theorem verified : ∃ d : Data 5 5 1 0 0 9, ∃ sel : Fin 147 → Aug 5 5 1 0 0 9,
    Verified d sel 117 0 :=
  ⟨d,sel,checked_of_unit d sel 117 0 supports stages depZero unitCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile21
