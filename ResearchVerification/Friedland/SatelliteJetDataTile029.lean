import ResearchVerification.Friedland.SquareH2.Tile029Block0
import ResearchVerification.Friedland.SquareH2.Tile029Block1
import ResearchVerification.Friedland.SquareH2.Tile029Block2
import ResearchVerification.Friedland.SquareH2.Tile029Block3

namespace ResearchVerification.Friedland.SatelliteJetTemplates
namespace Tile29

/-- Combine the four individually checked blocks into the full
entrywise identity for the original 144 by 144 minor. -/
private theorem factor_row (i : Fin 144) :
    ∀ j : Fin 144,
      ((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id i j =
        (lowerM*upperM) i j := by
  let e : Fin 4 × Fin 36 ≃ Fin 144 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := e.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact factor_block0 k
  · exact factor_block1 k
  · exact factor_block2 k
  · exact factor_block3 k

private theorem unitCheck : IsUnit ((minor d sel).map (Int.castRingHom ℂ)) := by
  apply TriangularProductCertificate.complex_unit (minor d sel) perm lowerM upperM
  · ext i j
    exact factor_row i j
  · exact TriangularProductCertificate.lower_tri lowerData
  · exact TriangularProductCertificate.upper_tri upperData
  · exact TriangularProductCertificate.lower_diag lowerData
  · exact upperDiag

theorem verified : ∃ d : Data 6 8 0 2 0 8, ∃ sel : Fin 144 → Aug 6 8 0 2 0 8,
    Verified d sel 120 0 :=
  ⟨d,sel,checked_of_unit d sel 120 0 supports stages depZero unitCheck⟩

#print axioms verified
end Tile29

end ResearchVerification.Friedland.SatelliteJetTemplates
