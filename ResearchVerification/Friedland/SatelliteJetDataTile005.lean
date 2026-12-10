import ResearchVerification.Friedland.SquareH2.Tile005Block0
import ResearchVerification.Friedland.SquareH2.Tile005Block1
import ResearchVerification.Friedland.SquareH2.Tile005Block2

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile5

private theorem factor_row (i : Fin 105) :
    ∀ j : Fin 105,
      ((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id i j =
        (lowerM*upperM) i j := by
  let e : Fin 3 × Fin 35 ≃ Fin 105 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := e.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact factor_block0 k
  · exact factor_block1 k
  · exact factor_block2 k

private theorem unitCheck : IsUnit ((minor d sel).map (Int.castRingHom ℂ)) := by
  apply TriangularProductCertificate.complex_unit (minor d sel) perm lowerM upperM
  · ext i j
    exact factor_row i j
  · exact TriangularProductCertificate.lower_tri lowerData
  · exact TriangularProductCertificate.upper_tri upperData
  · exact TriangularProductCertificate.lower_diag lowerData
  · exact upperDiag

theorem verified : ∃ d : Data 3 3 1 2 0 9, ∃ sel : Fin 105 → Aug 3 3 1 2 0 9,
    Verified d sel 75 0 :=
  ⟨d,sel,checked_of_unit d sel 75 0 supports stages depZero unitCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile5
