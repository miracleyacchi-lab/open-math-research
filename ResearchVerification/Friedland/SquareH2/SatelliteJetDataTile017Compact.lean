import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock0
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock1
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock2
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock3
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock4
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock5
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock6
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock7
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock8
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock9
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock10
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock11
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock12
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock13
import ResearchVerification.Friedland.SquareH2.Tile017PackedBlock14

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile17
open ResearchVerification.Friedland.SquareH2.PackedProduct
open Matrix

private theorem depRow (i : Fin 240) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 4 2 2).symm i) u=0 := by
  let E : Fin 15 × Fin 16 ≃ Fin 240 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact dep_block0 k
  · exact dep_block1 k
  · exact dep_block2 k
  · exact dep_block3 k
  · exact dep_block4 k
  · exact dep_block5 k
  · exact dep_block6 k
  · exact dep_block7 k
  · exact dep_block8 k
  · exact dep_block9 k
  · exact dep_block10 k
  · exact dep_block11 k
  · exact dep_block12 k
  · exact dep_block13 k
  · exact dep_block14 k

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 4 2 2 q) u

private theorem codeRow (i : Fin 240) :
    uCode i=packNat (base 240) (fun j => (upperM i j).val) := by
  let E : Fin 15 × Fin 16 ≃ Fin 240 := finProdFinEquiv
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

private theorem productRow (i : Fin 240) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode i := by
  let E : Fin 15 × Fin 16 ≃ Fin 240 := finProdFinEquiv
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

private theorem unitCheck : IsUnit ((minor d sel).map (Int.castRingHom ℂ)) :=
  ResearchVerification.Friedland.SquareH2.PackedProduct.complex_unit (minor d sel) perm lowerM upperM uCode
    codeRow productRow (TriangularProductCertificate.lower_tri lowerData)
    upperTri (TriangularProductCertificate.lower_diag lowerData) upperDiag

theorem verified : ∃ d : Data 4 4 2 2 0 17, ∃ sel : Fin 240 → Aug 4 4 2 2 0 17,
    Verified d sel 184 0 :=
  ⟨d,sel,checked_of_unit d sel 184 0 supports stages depZero unitCheck⟩

#print axioms verified
end ResearchVerification.Friedland.SatelliteJetTemplates.Tile17
