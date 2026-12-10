import ResearchVerification.Friedland.SquareH2.Tile013Block0
import ResearchVerification.Friedland.SquareH2.Tile013Block1
import ResearchVerification.Friedland.SquareH2.Tile013Block2

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile13

private theorem factor_row (i : Fin 126) :
    ∀ j : Fin 126,
      ((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id i j =
        (lowerM*upperM) i j := by
  let e : Fin 3 × Fin 42 ≃ Fin 126 := finProdFinEquiv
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

theorem verified : ∃ d : Data 4 4 1 1 0 10, ∃ sel : Fin 126 → Aug 4 4 1 1 0 10,
    Verified d sel 95 0 :=
  ⟨d,sel,checked_of_unit d sel 95 0 supports stages depZero unitCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile13
